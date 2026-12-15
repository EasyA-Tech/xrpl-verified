"""Compose application decisions, fee deduction, balance effects and reset.
The final state multiplexer is part of this explicit specification harness."""
import json, sys
from pathlib import Path
import z3 as z
from z3 import And, Or, Not, If, Extract, Implies
from verify import bv,sx,flag,low,demand
from check_flow import Circuit,digest,bit,wide

def verify(payment,transactor,operator,reset,folder):
    p,t,o,r=map(Circuit,[payment,transactor,operator,reset])
    zero=bv(0)
    # An admitted, ordinary, source-paid direct XRP transfer.
    maximum=100000000000000000
    before,dst,amount,fee,reserve,base=z.BitVecs('before dst amount fee reserve base',64)
    seq,size,options=z.BitVecs('seq items options',32)
    dest=z.BitVec('recipient',64)
    domain=And(before>=0,dst>=0,wide(before)+wide(dst)<=maximum,
               amount>0,amount<=maximum,fee>=0,fee<maximum,fee<=before,
               reserve>=0,wide(reserve)+wide(amount)<1<<63,base>=0,
               seq!=bv(0xffffffff,32),z.ULE(size,5200))
    # Sequence, fee, deposit policy and native branch.
    plain=bv(0x18001)
    paid=t.call('fee_balance',plain,zero,before,fee,reserve,zero)
    nextSeq=t.call('consume_seq',plain,sx(seq),zero,sx(seq),zero,zero)
    deposit=p.call('deposit',bv(1<<6)|(dest & ((1<<24)|(1<<1))),zero,zero)
    context=bv(3) | (dest & ((1<<2)|(1<<16))) | (deposit<<32)
    native=[before,paid,dst,amount,reserve,fee,base,context]
    code,debit,credit=[p.call('native_'+k,*native) for k in ('code','src','dst')]
    # Use the actual local code, closed final pass, no dry run, no retry,
    # no fail-hard. No ticket cleanup or persistent object deletions.
    flags=options & 0xfcc
    app=[sx(flags),sx(size),zero,code,fee<<1,before<<1]
    status,applied,attempts,kind,burn,meta=[o.call(k,*app) for k in
              ('final_code','applied','attempts','kind','burn','metadata')]
    # Rebuild the reset directly on the original payer and sequence.
    # For this admission domain the fee is fully covered.
    resetargs=[plain,before,fee,reserve,zero,z.ZeroExt(32,seq),z.ZeroExt(32,seq),zero]
    rc,rf,rb,rs,discard=[r.call('reset_'+k,*resetargs) for k in
               ('code','fee','balance','sequence','discard')]
    commit=applied==1
    full=kind==1
    charge=Or(kind==2,kind==3)
    firstLarge,secondLarge,protoFail,resetFail,persistFail=[bit(flags,i) for i in range(6,11)]
    soft,hard=bit(flags,2),bit(flags,3)
    resetOK=Not(Or(protoFail,resetFail))
    first=And(Or(code==0,Not(persistFail)),Not(hard),Or(Not(soft),resetOK))
    second=And(first,firstLarge,resetOK)
    final=Or(And(first,Not(firstLarge)),And(second,Not(secondLarge)))
    normal=And(code==0,Not(hard),Not(soft),Not(firstLarge))
    error=If(resetFail,bv(-192),bv(-182))
    expected=If(And(code!=0,persistFail),bv(-192),If(hard,bv(-182),
            If(And(Or(soft,firstLarge),Not(resetOK)),error,
            If(firstLarge,If(secondLarge,bv(-181),bv(145)),If(soft,bv(147),code)))))
    # Select only candidate effects retained by the modeled outer outcome.
    srcAfter=If(full,debit,If(charge,rb,before))
    dstAfter=If(full,credit,dst)
    seqAfter=If(full,nextSeq,If(charge,rs,sx(seq)))
    claims={
        'paths':And(*(p.total+t.total+o.total+r.total)),
        'local_codes':Or(code==0,code==104,code==139),
        'decision':And(commit==final,full==normal,charge==And(final,Not(normal)),
                       attempts==flag(first)+flag(second),Or(commit,kind==0)),
        'result_code':And(status==expected,meta==If(And(final,bit(flags,11)),attempts,zero),
                         Implies(full,status==0),
                         Implies(charge,status==If(firstLarge,bv(145),If(soft,bv(147),code))),
                         Implies(And(second,secondLarge),status==-181)),
        'reset_rebuild':And(rc==0,rf==fee,rb==paid,discard==1,rs==nextSeq),
        'fee_burn':And(burn==If(commit,fee,zero),burn>=0,burn<=fee),
        'sequence':z.ZeroExt(1,low(seqAfter))==z.ZeroExt(1,seq)+Extract(32,0,applied),
        'charge_only':Implies(charge,And(dstAfter==dst,wide(srcAfter)+wide(burn)==wide(before))),
        'full_effects':Implies(full,And(code==0,srcAfter==debit,dstAfter==credit,burn==fee)),
        'excluded':Implies(Not(commit),And(srcAfter==before,dstAfter==dst,seqAfter==sx(seq),burn==0))
    }
    cases={
        'transfer':full,
        'denied_claim':And(kind==2,status==139,Not(bit(dest,2)),fee>0),
        'unfunded_claim':And(kind==2,status==104,fee>0),
        'invariant_claim':And(code==0,kind==3,status==147,fee>0),
        'metadata_claim':And(code==0,Not(soft),kind==3,status==145,fee>0),
        'double_oversize':And(code==0,attempts==2,status==-181,Not(commit),fee>0),
        'protocol_rejection':And(code==0,soft,Not(hard),protoFail,Not(resetFail),Not(commit))
    }
    folder.mkdir(exist_ok=True,parents=True)
    results={}
    for k,expr in list(claims.items())+list(cases.items()):
        s=z.SolverFor('QF_BV')
        s.set(timeout=60000)
        s.add(domain,Not(expr) if k in claims else expr)
        (folder/(k+'.smt2')).write_text('(set-logic QF_BV)\n'+s.to_smt2())
        result=s.check()
        print('commit',k,result,flush=True)
        if k in claims and result==z.sat:print(s.model())
        demand(result==(z.unsat if k in claims else z.sat),k)
        results[k]=str(result)
    report=dict(z3=z.get_version_string(),queries=results)
    for path,circuit in zip([payment,transactor,operator,reset],[p,t,o,r]):
        report[path.stem]=digest(path)
        report[path.stem+'_entries']=sorted(circuit.used)
    (folder/'results.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':verify(*map(Path,sys.argv[1:]))
