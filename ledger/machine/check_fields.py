"""One-visit field comparisons and one dispatch of the amount-depth recursion."""
import hashlib, json, struct, sys
from pathlib import Path
import z3 as z
from verify import Image, demand, flag, query, bv

def equations():
    old,new,same,deleted,missing,active,v11,v12=z.Bools(
        'old new same deleted missing active v11 v12')
    native,mpt,neg,children=z.Bools('native mpt neg children')
    kind=z.BitVec('kind',16)
    prior,post,scale,depth,tag=z.BitVecs('prior post scale depth tag',32)
    diff,value=z.BitVecs('diff value',64)
    def any_bit(mask):return diff & mask != 0
    flags=z.Or((prior&262144)!=(post&262144),z.And(prior&65536!=0,post&65536==0))
    bad=z.Or(any_bit(3),z.And(kind==136,z.Or(any_bit(2044),z.And(v12,any_bit(2048)))),
             z.And(kind==137,z.Or(any_bit(268431372),z.And(v11,flags))),
             z.And(kind==132,v11,any_bit(68451041484)))
    stable=z.Or(missing,deleted,z.Not(active),z.Not(bad))
    delta=z.Or(old!=new,z.And(old,new,z.Not(same)))
    legal=z.And(z.Or(z.Not(native),z.Not(z.ULT(bv(10**17),value))),
                z.Or(z.Not(mpt),z.And(z.Not(neg),scale==0,z.Not(z.ULT(bv(2**63-1),value)))))
    recursive=z.Or(tag==14,tag==15,tag==10001,tag==10002)
    issue=z.Or(depth>10,z.And(tag==6,z.Not(legal)),z.And(recursive,children))
    cfg=flag(active)+2*flag(v11)+4*flag(v12)
    args=[flag(native),flag(mpt),flag(neg),z.SignExt(32,scale),value]
    return [('field_delta',[flag(old),flag(new),flag(same)],flag(delta)),
            ('fixed_entry',[z.ZeroExt(48,kind),z.ZeroExt(32,prior),z.ZeroExt(32,post),diff,cfg,
                            flag(deleted),flag(missing)],flag(stable)),
            ('amount_scalar',args,flag(legal)),
            ('amount_node',[z.ZeroExt(32,tag),z.SignExt(32,depth),*args,flag(children)],flag(issue))]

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
    for name,before,after in [('amount_node',0x00a00313,0x00900313),
                               ('fixed_entry',0x08400313,0x08500313)]:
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
    print('All contracts closed. Both field changes detected.')
if __name__=='__main__':
    main()
