"""Check release reset projections against independent fee and state equations."""
from pathlib import Path
import hashlib, json, struct, sys
import z3 as z
from z3 import And, Or, Not, If, Extract, Implies
from verify import Image, query, paths, flag, sx, bv, low, demand

def contracts():
    args=z.BitVecs('observation balance requested reserve cap transaction account status',64)
    w,balance,requested,reserve,cap,tx,acct,status=args
    def bit(i):return Extract(i,i,w)==1
    def upper(x):return Extract(63,32,x)
    def minimum(x,y):return If(x<=y,x,y)
    zero=bv(0)
    seq=low(tx)
    current,count=low(acct),upper(acct)
    cleanup=sx(upper(w))
    original,invariant=sx(low(status)),sx(upper(status))

    sponsored=And(bit(12),bit(20))
    funded=And(sponsored,bit(14))
    cosigned=And(sponsored,Not(bit(14)))
    delegated=bit(13)
    separate=Or(sponsored,delegated)
    # A repeated lookup of the source returns the same record.
    valid=And(bit(0),Or(Not(separate),bit(15)),Or(bit(16),funded))
    amount=If(bit(16),balance,zero)
    limited=And(funded,bit(17))
    free=If(amount>reserve,amount-reserve,zero)
    ceiling=If(cosigned,free,If(limited,minimum(amount,cap),amount))
    charged=If(valid,minimum(ceiling,requested),zero)
    remaining=amount-charged
    payer=If(funded,If(delegated,bv(5),bv(4)),If(cosigned,bv(3),If(delegated,bv(2),bv(1))))

    ticket=And(seq==0,bit(1))
    erased=And(valid,ticket,bit(2),bit(10),bit(11))
    proposal=And(erased,bit(3),bit(4))
    code=If(Not(valid),bv(-192),If(And(ticket,Not(erased)),bv(-195),If(proposal,cleanup,zero)))
    ok=code==zero
    spec={
        'reset_code':code,
        'reset_fee':charged,
        'reset_balance':If(valid,remaining,balance),
        'reset_present':flag(If(valid,Or(Not(funded),remaining!=0),bit(16))),
        'reset_sequence':sx(If(And(valid,Not(ticket)),seq+1,current)),
        'reset_count':sx(If(erased,count-1,count)),
        'reset_count_present':flag(And(bit(11),Not(And(erased,count==1)))),
        'reset_ticket':flag(erased),
        'reset_proposal':flag(proposal),
        'reset_updates':If(ok,If(separate,bv(8)+payer,bv(1)),zero),
        'reset_discard':bv(1),
        'claim_code':If(ok,If(original==invariant,original,bv(-182)),code),
        'claim_fee':charged,
        'claim_scope':If(ok,bv(2),zero),
        'claim_checked_fee':If(ok,charged,zero),
        'claim_checked_code':If(ok,original,zero)
    }
    def accounting(actual_fee,actual_balance):
        # Independent of the bit-vector return contract. Use widened addition
        # to rule out modular conservation on nonnegative monetary inputs.
        nonnegative=And(valid,balance>=0,requested>=0,reserve>=0,cap>=0)
        wide=lambda x:z.SignExt(1,x)
        return Implies(nonnegative,And(
            actual_fee>=0, actual_fee<=requested, actual_fee<=amount, actual_balance>=0,
            wide(actual_balance)+wide(actual_fee)==wide(amount),
            Implies(limited,actual_fee<=cap),
            Implies(cosigned,actual_balance>=minimum(amount,reserve))))
    return args,spec,accounting

def compiled_value(image,name,args):
    value=bv(0)
    for guard,ret in paths(image,name,args):
        value=If(guard,ret,value)
    return value

def main():
    path,folder=map(Path,sys.argv[1:])
    data=path.read_bytes()
    image=Image(data)
    folder.mkdir(parents=True,exist_ok=True)
    args,spec,accounting=contracts()
    demand(set(spec)==set(image.functions),'contract coverage')
    records={}
    for name,expected in spec.items():
        solver,n=query(image,name,args,expected)
        if name=='reset_balance':
            # Both entry points separately check for missing paths.
            safety=accounting(compiled_value(image,'reset_fee',args),
                              compiled_value(image,'reset_balance',args))
            mismatch=Or(*solver.assertions())
            solver=z.SolverFor('QF_BV')
            solver.set(timeout=60000)
            solver.add(Or(mismatch,Not(safety)))
        (folder/(name+'.smt2')).write_text('(set-logic QF_BV)\n'+solver.to_smt2())
        result=solver.check()
        print(name,n,result,flush=True)
        if result==z.sat:print(solver.model(),flush=True)
        demand(result==z.unsat,'contract mismatch '+name)
        a,b=image.functions[name]
        records[name]=dict(start=hex(a),instructions=(b-a)//4,terminal_guards=n,query_result=str(result))

    # In private copies perturb the sponsor reserve subtraction, sequence
    # increment and protocol invariant failure result, respectively.
    controls={}
    for name,before,after in [
            ('reset_fee',0x40d585b3,0x00d585b3),
            ('reset_sequence',0x00150813,0x00250813),
            ('claim_code',0xf4a50513,0xf4b50513)]:
        a,b=image.functions[name]
        pc,=[p for p in range(a,b,4) if image.word(p)==before]
        changed=bytearray(data)
        struct.pack_into('<I',changed,image.offset(pc,True),after)
        solver,_=query(Image(changed),name,args,spec[name])
        demand(solver.check()==z.sat,'negative control undetected '+name)
        controls[name]=dict(pc=hex(pc),original=hex(before),modified=hex(after),query_result='sat')
    report=dict(elf_sha256=hashlib.sha256(data).hexdigest(),z3=z.get_version_string(),
                functions=records,negative_controls=controls)
    (folder/'results.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    main()
