"""Default-parameter decision contracts for the extracted, log-free build."""
from verify import Image, query, flag, bv, sx, div32, demand
import hashlib, json, sys
from pathlib import Path
import z3 as z

def contracts():
    pp,tt,aa,ff=z.BitVecs('previous total agreeing finished',16)
    propose,late,stall,anytx=z.Bools('propose late stalled anyTransactions')
    p,t,a,f=[z.ZeroExt(48,i) for i in [pp,tt,aa,ff]]
    def enough(agree,total,count):
        # Max numerator is 6,553,600 and max denominator is 65,536.
        n=z.ZeroExt(16,agree) + z.If(count,bv(1,32),bv(0,32))
        d=z.ZeroExt(16,total) + z.If(count,bv(1,32),bv(0,32))
        return z.UGE(div32(bv(100,32)*n,d),bv(80,32))
    yes=z.If(tt==0,late,z.Or(stall,enough(aa,tt,propose)))
    yield 'reached',[a,t,flag(propose),flag(late),flag(stall)],flag(yes)
    pm,el=z.BitVecs('previousMs elapsedMs',32)
    old,now=z.ZeroExt(32,pm),z.ZeroExt(32,el)
    wait=z.Or(now<=1950,z.And(t<z.UDiv(p*3,4),now<old+1950))
    voted=z.If(tt==0,now>15000,z.Or(stall,enough(aa,tt,propose)))
    moved=z.If(tt==0,now>15000,enough(ff,tt,False))
    expired=z.And(now>15000,z.Or(now>120000,10*old<now))
    decision=z.If(wait,bv(0),z.If(voted,bv(3),z.If(moved,bv(1),z.If(expired,bv(2),bv(0)))))
    yield 'decision',[p,t,a,f,sx(pm),sx(el),flag(stall),flag(propose)],decision
    prev,since,opened,idle=[sx(x) for x in z.BitVecs('last since opened idle',32)]
    close=z.Or(prev < -1000,prev>600000,since>600000,2*(a+f)>p,
               z.If(anytx,z.And(opened>=2000,opened>=prev/2),since>=idle))
    yield 'should_close',[flag(anytx),p,a,f,prev,since,opened,idle],flag(close)

def main():
    data=Path(sys.argv[1]).read_bytes()
    image=Image(data)
    target=Path(sys.argv[2])
    target.mkdir(parents=True,exist_ok=True)
    records={}
    for name,args,spec in contracts():
        solver,n=query(image,name,args,spec)
        (target/(name+'.smt2')).write_text('(set-logic QF_UFBV)\n'+solver.to_smt2())
        result=solver.check()
        print(name,n,result,flush=True)
        demand(result==z.unsat,'proof did not close')
        start,end=image.functions[name]
        records[name]=dict(start=hex(start),instructions=(end-start)//4,
                           terminal_guards=n,query_result=str(result))
    demand(set(records)==set(image.functions),'contract coverage')
    report=dict(elf_sha256=hashlib.sha256(data).hexdigest(),z3=z.get_version_string(),
                functions=records)
    (target/'results.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':
    main()
