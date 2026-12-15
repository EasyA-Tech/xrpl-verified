"""Relate outputs of the Transactor and Payment ELFs on one shared input.
No data is read from previous solver answers. The functions are composed
by substituting their full, guarded RISC-V expressions."""
import hashlib, json, sys
from pathlib import Path
import z3 as z
from z3 import And, Or, Not, If, Extract
from verify import Image, paths, bv, sx, flag, low, demand

class Circuit:
    def __init__(self,elf):
        self.image=Image(elf.read_bytes())
        self.used=set()
        self.total=[]
    def call(self,name,*args):
        self.used.add(name)
        params=[z.BitVec('arg_'+str(i),64) for i in range(len(args))]
        exits=paths(self.image,name,params)
        value=bv(0)
        for guard,ret in exits:
            value=If(guard,ret,value)
        # All possible paths were built before specialization. If the coverage
        # obligations were false, the enclosing query would have a witness.
        def wire(expr):
            return z.simplify(z.substitute(expr,*zip(params,args)))
        self.total.append(wire(Or([g for g,_ in exits])))
        return wire(value)

def bit(x,i):return Extract(i,i,x)==1
def wide(x):return z.SignExt(3,x)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def verify(payment,transactor,folder):
    p=Circuit(payment)
    t=Circuit(transactor)
    zero=bv(0)
    before,dst,amount,fee,reserve,base=z.BitVecs('before destination amount fee reserve base',64)
    curr,seq=z.BitVecs('accountSequence txSequence',32)
    cfg=z.BitVec('rules',9)
    flags,dFlags=z.BitVecs('keyInfo receiverInfo',64)
    # Canonical packet of the Lean theorem. Distinct existing ordinary
    # accounts, no optional fields except the signature, no previous ID.
    # The destination can still be a pseudo-account or require a tag.
    w=bv(sum(1<<i for i in [9,10,17,25,26,38])) | z.ZeroExt(55,cfg) | (dFlags & (1<<40))
    extra=p.call('features',w)
    mask=p.call('flag_mask',w)
    flight=p.call('flight',w,zero,zero)
    claim=p.call('claim',w,zero,zero,zero,zero,zero,zero)
    sign=p.call('single',flags)
    plain=bv(0x18001)
    sequence=t.call('check_seq',plain,sx(seq),zero,sx(curr))
    prior=t.call('check_prior',plain,zero,zero)
    consume=[plain,sx(seq),zero,sx(curr),zero,zero]
    ccode=t.call('consume_code',*consume)
    nextSeq=t.call('consume_seq',*consume)
    charge=[plain,zero,before,fee,reserve,zero]
    fcode=t.call('fee_code',*charge)
    paid=t.call('fee_balance',*charge)
    updated=t.call('fee_update',*charge)
    deposit=p.call('deposit',bv(1<<6)|(dFlags & ((1<<24)|(1<<1))),zero,zero)
    context=bv(3) | (dFlags & ((1<<2)|(1<<16))) | (deposit<<32)
    args=[before,paid,dst,amount,reserve,fee,base,context]
    code,debit,credit,password,called=[p.call('native_'+name,*args)
          for name in ('code','src','dst','password','auth')]
    maximum=100000000000000000
    # Well-funded for the fee, even if the requested transfer is too high.
    # 67 bits suffice for all sums of the input signed 64-bit words below.
    domain=And(before>=0,dst>=0,wide(before)+wide(dst)<=maximum,
               amount>0,amount<=maximum,fee>=0,fee<=before,fee<maximum,
               reserve>=0,wide(reserve)+wide(amount)<1<<63,base>=0,
               curr!=bv(0xffffffff,32))
    admitted=And(extra==1,(zero&mask)==0,flight==0,claim==0,sign==0,sequence==0,
                 prior==0,ccode==0,fcode==0)
    accepted=And(admitted,code==0)
    authorized=Or(And(bit(flags,2),bit(flags,3)),And(bit(flags,5),Not(bit(flags,20))))
    sufficient=And(wide(amount)+wide(reserve)<=wide(before),
                   wide(amount)+wide(fee)<=wide(before))
    exception=And(dst<=base,amount<=base)
    depositOK=Or(Not(bit(dFlags,24)),bit(dFlags,1),exception)
    expected=And(curr==seq,authorized,Not(bit(dFlags,40)),sufficient,Not(bit(dFlags,2)),depositOK)
    # The comparisons use the concrete compiled outputs. Failure preservation
    # refers to the local native stage after fee deduction, before reset.
    claims={
        'complete_paths':And(*(p.total+t.total)),
        'admission':And(accepted==expected,mask==bv(0x3ff0ffff)),
        'fee_and_sequence':z.Implies(admitted,And(
            wide(paid)+wide(fee)==wide(before),updated==flag(fee!=0),
            z.ZeroExt(1,low(nextSeq))==z.ZeroExt(1,curr)+1)),
        'debit':z.Implies(accepted,wide(debit)==wide(before)-wide(fee)-wide(amount)),
        'credit':z.Implies(accepted,wide(credit)==wide(dst)+wide(amount)),
        'reserve':z.Implies(accepted,And(debit>=0,wide(debit)>=wide(reserve)-wide(fee))),
        'destination':z.Implies(accepted,And(credit>=0,credit<=maximum,
            password==0,called==flag(Not(exception)))),
        'local_failure':z.Implies(And(admitted,code!=0),And(
            debit==paid,credit==dst,password==flag(bit(dFlags,16)),
            code==If(sufficient,bv(139),bv(104))))
    }
    # Compose the two independently checked equalities by substitution.
    # This final identity has only widened operands. No modular wrap is
    # possible in 67 bits for a sum or difference of five signed words.
    x,y,f,a=z.BitVecs('originalSrc originalDst transferFee paymentAmount',64)
    claims['conservation']=(wide(x)-wide(f)-wide(a))+(wide(y)+wide(a))+wide(f)==wide(x)+wide(y)
    folder.mkdir(exist_ok=True,parents=True)
    results={}
    # Check both existence and non-vacuity of the key branches.
    cases={'success':accepted,'denied':And(admitted,code==139),'unfunded':And(admitted,code==104),
           'small_deposit':And(accepted,bit(dFlags,24),Not(bit(dFlags,1)),called==0),
           'preauthorized':And(accepted,bit(dFlags,24),bit(dFlags,1),called==1),
           'wrong_sequence':And(authorized,seq!=curr,Not(admitted))}
    for k,expr in list(claims.items())+list(cases.items()):
        s=z.SolverFor('QF_BV')
        s.set(timeout=60000)
        s.add(domain,Not(expr) if k in claims else expr)
        (folder/(k+'.smt2')).write_text('(set-logic QF_BV)\n'+s.to_smt2())
        result=s.check()
        print('flow',k,result,flush=True)
        if k in claims and result==z.sat:print(s.model())
        demand(result==(z.unsat if k in claims else z.sat),k)
        results[k]=str(result)
    report=dict(z3=z.get_version_string(),payment=digest(payment),transactor=digest(transactor),
                payment_entries=sorted(p.used),transactor_entries=sorted(t.used),queries=results)
    (folder/'results.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':verify(*map(Path,sys.argv[1:]))
