"""Full-input RV64 contracts for five projected ledger invariants."""
import hashlib, json, struct, sys
from pathlib import Path
import z3 as z
from verify import Image, demand, flag, query, bv

def equations():
    prior,fix,absent,has,ml,mh,badOld,badNew,ml2,mh2=z.Bools(
        'prior fix absent has ml mh badOld badNew ml2 mh2')
    t,u=z.BitVecs('t u',16)
    a,b,c,d=z.BitVecs('a b c d',64)
    flags,n,seq,height=z.BitVecs('flags n seq height',32)
    ps,regular,permitted,success,vault,lending=z.Bools(
        'ps regular permitted success vault lending')
    def tag(k,*bits):
        return sum((flag(p)<<(16+i) for i,p in enumerate(bits)),z.ZeroExt(48,k))
    def test(bit):
        return flags & (1<<bit) != 0
    def line(invalid):
        return flag(z.Not(z.If(u==114,z.Or(z.And(fix,prior),invalid),prior)))
    trust=line(z.Or(ml,mh))
    freeze=line(z.Or(z.And(test(25),z.Not(test(22))),z.And(test(26),z.Not(test(23)))))
    old=tag(t,ml,mh,badOld,z.BoolVal(False),absent)
    new=tag(u,ml2,mh2,badNew,has)
    def bad_offer(k,v,w,l,h):
        return z.And(k==111,z.Or(v<0,w<0,z.And(l,h)))
    offer=flag(z.Not(z.Or(prior,z.And(z.Not(absent),bad_offer(t,a,b,ml,mh)),
                          bad_offer(u,c,d,ml2,mh2))))
    def bad_escrow(k,v,native,token,bad):
        return z.And(k==117,z.Or(v<=0,z.If(native,v>=10**17,z.And(z.Not(token),bad))))
    issues=z.And(u==126,has)
    invalid=z.Or(prior,z.And(z.Not(absent),bad_escrow(t,a,ml,mh,badOld)),
                 bad_escrow(u,c,ml2,mh2,badNew),
                 z.And(z.Or(u==126,u==127),z.Or(c<0,z.And(has,d<0))))
    escrow=flag(z.Not(z.If(issues,z.Or(z.And(fix,invalid),z.ULT(c,d)),invalid)))
    special=z.And(ps,z.Or(vault,lending))
    creation=flag(z.Or(n==0,z.And(n==1,success,z.Or(regular,permitted),
        z.If(special,z.And(permitted,seq==0,flags==0x1900000),seq==height))))
    mask=flag(regular)+2*flag(permitted)+4*flag(z.Not(success))+8*flag(vault)+16*flag(lending)
    count=z.ZeroExt(32,z.If(z.And(absent,u==97),n+1,n))
    extend=lambda word:z.ZeroExt(32,word)
    return [('line_issue',[flag(prior),flag(fix),tag(u,ml,mh)],trust),
            ('line_freeze',[flag(prior),flag(fix),tag(u),extend(flags)],freeze),
            ('offer_check',[flag(prior),old,a,b,new,c,d],offer),
            ('escrow_check',[flag(prior),flag(fix),old,a,new,c,d],escrow),
            ('create_check',[extend(n),extend(seq),extend(flags),extend(height),flag(ps),mask],creation),
            ('create_count',[extend(n),flag(z.Not(absent)),tag(u)],count)]

def main():
    data=Path(sys.argv[1]).read_bytes()
    image=Image(data)
    target=Path(sys.argv[2])
    target.mkdir(parents=True,exist_ok=True)
    records={}
    specs={name:(args,spec) for name,args,spec in equations()}
    demand(set(image.functions)==set(specs),'contract coverage')
    for name,(args,expected) in specs.items():
        solver,count=query(image,name,args,expected)
        (target/(name+'.smt2')).write_text('(set-logic QF_BV)\n'+solver.to_smt2())
        result=solver.check()
        print(name,count,result,flush=True)
        demand(result==z.unsat,'proof did not close')
        start,end=image.functions[name]
        records[name]=dict(start=hex(start),instructions=(end-start)//4,
                           terminal_guards=count,query_result=str(result))
    controls={}
    # In-memory changes.
    for name,before,after in [('line_issue',0x07200713,0x07300713),
                               ('create_check',0x019005b7,0x018005b7)]:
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
    print('All contracts closed. Both guard changes detected.')
if __name__=='__main__':
    main()
