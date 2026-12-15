"""RV64 equivalence contracts for three extracted XRP invariant checks."""
import hashlib, json, struct, sys
from pathlib import Path
import z3 as z
from verify import Image, demand, flag, query, bv, paths

def equations():
    fee,auth,v,b,w,c=z.BitVecs('fee auth v b w c',64)
    prior=z.BitVec('prior',128)
    t,u=z.BitVecs('t u',16)
    x,y,absent,deleted,bad=z.Bools('x y absent deleted bad')
    cap=bv(10**17)
    lo,hi=z.Extract(63,0,prior),z.Extract(127,64,prior)
    tag=lambda tag,aux,mode:z.Concat(bv(0,46),z.If(mode,bv(1,1),bv(0,1)),
                                   z.If(aux,bv(1,1),bv(0,1)),tag)
    first,last=tag(t,x,absent),tag(u,y,deleted)
    valid=lambda f,bal:z.And(f,bal>=0,bal<=cap)
    pre=z.Or(absent,t!=97,valid(x,b))
    post=z.Or(u!=97,valid(y,c))
    okFee=z.And(fee>=0,fee<cap,fee<=auth)
    okNet=z.And(prior<=0,-prior==z.SignExt(64,fee))
    okBal=z.And(z.Not(bad),pre,post)
    def value(k,aux,a,d):
        return z.If(k==97,d,z.If(k==120,a-d,
            z.If(z.And(z.Or(k==117,k==144),aux),a,bv(0))))
    taken=z.If(absent,bv(0),value(t,x,v,b))
    given=z.If(z.And(deleted,u!=97),bv(0),value(u,y,w,c))
    net=prior-z.SignExt(64,taken)+z.SignExt(64,given)
    inputs=[lo,hi,first,v,b,last,w,c]
    return [('inv_fee',[fee,auth],flag(okFee)),
            ('inv_net',[lo,hi,fee],flag(okNet)),
            ('inv_balances',[flag(bad),first,b,last,c],flag(okBal)),
            ('inv_low',inputs,z.Extract(63,0,net)),
            ('inv_high',inputs,z.Extract(127,64,net))]
def split_add(lo,hi,amount):
    return lo+amount,hi+(amount>>63)+flag(z.ULT(lo+amount,lo))
def split_sub(lo,hi,amount):
    return lo-amount,hi-(amount>>63)-flag(z.ULT(lo,amount))

def parts_query(image,name,args,expected):
    # A single unsat result proves both general arithmetic lemmas, complete
    # path coverage and two guarded facts for every path. For every possible
    # input on that path the proposed operands must be the specified ones,
    # and the instruction result must be the corresponding word calculation.
    body=expected.arg(0)
    prior=body.arg(0).arg(0)
    debit=body.arg(0).arg(1).arg(0)
    credit=body.arg(1).arg(0)
    demand(body.eq(prior-z.SignExt(64,debit)+z.SignExt(64,credit)),'sum shape')
    low=name=='inv_low'
    demand(expected.eq(z.Extract(63,0,body) if low else z.Extract(127,64,body)),'projection')
    lo,hi,_,v,b,_,w,c=args
    demand(lo.eq(z.Extract(63,0,prior)) and hi.eq(z.Extract(127,64,prior)),'wide ABI')
    word=z.BitVec('arbitraryAmount',64)
    exits=paths(image,name,args)
    fail=[z.Not(z.Or([cond for cond,_ in exits]))]
    for f,exact in [(split_add,prior+z.SignExt(64,word)),(split_sub,prior-z.SignExt(64,word))]:
        l,h=f(lo,hi,word)
        fail.append(z.Concat(h,l)!=exact)
    # Identify candidate operands by equality of normalized return expressions.
    # The masked forms below are checked against the specification under each
    # path guard. They do not restrict the inputs reaching the machine code.
    m,n=args[2],args[5]
    old=(v & ((m << 47)>>63)) if low else v
    new=(w & (flag((n & 196608)!=65536)-1)) if low else w
    def norm(term):
        return z.simplify(term,bv_sort_ac=True)
    options=[]
    for d in [bv(0),b,v-b,old]:
        for a in [bv(0),c,w-c,new]:
            l,h=split_add(*split_sub(lo,hi,d),a)
            options.append((d,a,l if low else h))
    raw=[]
    for guard,actual in exits:
        choices=[(d,a,result) for d,a,result in options if norm(actual).eq(norm(result))]
        demand(len(choices)==1,'word form: '+str(actual))
        d,a,result=choices[0]
        # Normalize the candidate word with the same Z3 simplifier used
        # for registers in the instruction interpreter. Also require Z3
        # to prove the unsimplified word comparison separately.
        raw.append(z.And(guard,z.Or(d!=debit,a!=credit,actual!=result)))
        fail.append(z.And(guard,z.Or(d!=debit,a!=credit,norm(actual)!=norm(result))))
    unnormalized=z.SolverFor('QF_BV')
    unnormalized.set(timeout=60000)
    unnormalized.add(z.Or(fail[:3]+raw))
    demand(unnormalized.check()==z.unsat,'word normalization')
    solver=z.SolverFor('QF_BV')
    solver.set(timeout=60000)
    solver.add(z.Or(fail))
    return solver,len(exits)

def main():
    data=Path(sys.argv[1]).read_bytes()
    image=Image(data)
    target=Path(sys.argv[2])
    target.mkdir(parents=True,exist_ok=True)
    records={}
    specs={name:(args,spec) for name,args,spec in equations()}
    demand(set(image.functions)==set(specs),'contract coverage')
    for name,(args,expected) in specs.items():
        solve=parts_query if name in ('inv_low','inv_high') else query
        solver,count=solve(image,name,args,expected)
        (target/(name+'.smt2')).write_text('(set-logic QF_BV)\n'+solver.to_smt2())
        result=solver.check()
        print(name,count,result,flush=True)
        demand(result==z.unsat,'proof did not close')
        start,end=image.functions[name]
        records[name]=dict(start=hex(start),instructions=(end-start)//4,
                           terminal_guards=count,query_result=str(result))
    controls={}
    # In-memory changes to the supply limit and channel type test.
    for name,before,after in [('inv_fee',0xec560613,0xec660613),
                               ('inv_high',0x07800693,0x07900693)]:
        start,end=image.functions[name]
        pc,=[p for p in range(start,end,4) if image.word(p)==before]
        changed=bytearray(data)
        struct.pack_into('<I',changed,image.offset(pc,True),after)
        solver,_=query(Image(changed),name,*specs[name])
        demand(solver.check()==z.sat,'undetected change')
        controls[name]=dict(pc=hex(pc),original=hex(before),modified=hex(after),query_result='sat')
    report=dict(elf_sha256=hashlib.sha256(data).hexdigest(),z3=z.get_version_string(),
                functions=records,negative_controls=controls)
    (target/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print('All contracts closed. Both accounting changes detected.')
if __name__=='__main__':
    main()
