"""Six finite-width contracts at the vault helper ABIs."""
import hashlib,json,struct,sys
from pathlib import Path
import z3 as z
from verify import Image,demand,flag,query,bv

def equations():
    now,sub,red=z.BitVecs('now sub red',32)
    kind=z.BitVec('kind',8)
    tx=z.BitVec('tx',16)
    hasKind,hasSub,hasRed,inclusive=z.Bools('hasKind hasSub hasRed inclusive')
    value,charge,issued,total,available=z.BitVecs('value charge issued total available',64)
    present,native,fix,sender,nominal,paid,enforce,found=z.Bools(
        'present native fix sender nominal paid enforce found')
    def wide(w):return z.ZeroExt(64-w.size(),w)
    # RV64 psABI widens to 32 bits then sign-extends the argument to XLEN.
    def arg32(w):return z.SignExt(32,w)
    a,b=wide(sub),wide(red)
    gap=z.And(z.Not(z.ULT(b,a+180)),z.ULT(b,a+946708560))
    close=z.And(hasKind,kind==1)
    expired=z.And(hasSub,z.If(inclusive,z.Not(z.ULT(now,sub)),z.ULT(sub,now)))
    phase=z.If(z.Not(close),bv(0),z.If(z.Not(z.And(hasSub,z.ULT(sub,now))),bv(1),
               z.If(z.And(hasRed,z.Not(z.ULT(now,red))),bv(3),bv(2))))
    adjust=z.And(native,z.If(fix,paid,z.And(sender,nominal)))
    corrected=z.If(adjust,value+charge,value)
    collapse=z.And(native,z.Or(fix,z.And(sender,nominal)))
    kept=z.And(present,z.Or(z.Not(collapse),corrected!=0))
    removed=z.If(z.And(tx==67,found),z.And(issued==0,total==0,available==0),z.Not(enforce))
    args=[flag(i) for i in (present,native,fix,sender,nominal,paid)]+[value,charge]
    return [('vault_gap',[arg32(sub),arg32(red)],flag(gap)),
            ('vault_expired',[arg32(now),flag(hasSub),arg32(sub),flag(inclusive)],flag(expired)),
            ('vault_phase',[arg32(now),flag(hasKind),wide(kind),flag(hasSub),arg32(sub),flag(hasRed),arg32(red)],phase),
            ('vault_present',args,flag(kept)),
            ('vault_delta',args,z.If(present,corrected,bv(0))),
            ('vault_remove',[wide(tx),flag(enforce),flag(found),issued,total,available],flag(removed))]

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
    for name,before,after in [('vault_gap',0x0b450693,0x0b550693),
                               ('vault_remove',0x04300813,0x04200813)]:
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
    print('All contracts closed. Both vault changes detected.')
if __name__=='__main__':
    main()
