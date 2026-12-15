"""Contracts for the channel timing projections, including uint32 wrap and saturation."""
import hashlib, json, struct, sys
from pathlib import Path
import z3 as z
from verify import Image, demand, sx, flag, query, bv

def contracts():
    t,d,m,n=z.BitVecs('now delay mark proposed',32)
    fixed,present,second=z.Bools('cleanup32 hasMark hasExpiry')
    past=lambda mark:z.If(fixed,z.UGT(t,mark),z.UGE(t,mark))
    # Unsigned carry iff the low word of the sum is smaller than either operand.
    deadline=z.If(z.And(fixed,z.ULT(t+d,t)),bv(0xffffffff,32),t+d)
    earliest=z.If(z.And(present,z.ULT(m,deadline)),m,deadline)
    reject=z.If(fixed,bv(139),bv(-296))
    timing=[flag(fixed),sx(t)]
    yield 'channel_after',[sx(t),sx(m)],flag(z.ULT(m,t))
    yield 'channel_add',timing+[sx(d)],sx(deadline)
    yield 'channel_expired',timing+[flag(present),sx(m)],flag(z.And(present,past(m)))
    yield 'channel_end',timing+[flag(present),sx(m),flag(second),sx(n)],flag(
        z.Or(z.And(present,past(m)),z.And(second,past(n))))
    args=timing+[sx(d),flag(present),sx(m)]
    yield 'channel_fund',args+[sx(n)],z.If(z.ULT(n,earliest),reject,bv(0))
    yield 'channel_schedule',args,sx(earliest)

def main():
    data = Path(sys.argv[1]).read_bytes()
    image = Image(data)
    target = Path(sys.argv[2])
    target.mkdir(parents=True,exist_ok=True)
    records = {}
    specs = {name:(args,spec) for name,args,spec in contracts()}
    demand(set(image.functions)==set(specs), 'contract coverage')
    for name,(args,expected) in specs.items():
        solver,count = query(image,name,args,expected)
        (target/(name+'.smt2')).write_text('(set-logic QF_UFBV)\n'+solver.to_smt2())
        result = solver.check()
        print(name,count,result,flush=True)
        demand(result==z.unsat, 'proof did not close')
        start,end = image.functions[name]
        records[name] = dict(start=hex(start),instructions=(end-start)//4,
                             terminal_guards=count,query_result=str(result))
    # Negative controls change release-build instruction immediates only in memory.
    controls = {}
    for name,before,after in [("channel_expired",0x154513,0x54513), ("channel_fund",0x08b00513,0x08c00513)]:
        start,end = image.functions[name]
        pc, = [p for p in range(start,end,4) if image.word(p)==before]
        changed = bytearray(data)
        struct.pack_into('<I',changed,image.offset(pc,True),after)
        solver,_ = query(Image(changed),name,*specs[name])
        demand(solver.check()==z.sat, 'undetected change')
        controls[name] = dict(pc=hex(pc),original=hex(before),modified=hex(after),query_result='sat')
    report = dict(elf_sha256=hashlib.sha256(data).hexdigest(),z3=z.get_version_string(),
                  functions=records,negative_controls=controls)
    (target/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print('All contracts closed. Both channel changes detected.')
if __name__=='__main__':
    main()
