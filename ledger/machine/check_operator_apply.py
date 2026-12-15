"""Independent contracts for the final application and metadata gates."""
from pathlib import Path
import hashlib, json, struct, sys
import z3 as z
from z3 import And, Or, Not, If, Extract
from verify import Image, query, flag, sx, bv, demand

def contracts():
    flags,size,pre,local = z.BitVecs('viewFlags journalSize preclaim applyResult',32)
    fee,limit = z.BitVecs('feeWord limitWord',64)
    args=[sx(flags),sx(size),sx(pre),sx(local),fee,limit]
    def bit(i):return Extract(i,i,flags)==1
    opened,hard,retry,dry=bit(0),bit(4),bit(5),bit(12)
    firstLarge,lastLarge,protoFail,resetFail,persistFail,hasMeta=[bit(i) for i in range(6,12)]
    # Eligibility and persistence. Compare the journal size as unsigned.
    initial=If(z.UGT(size,5200),bv(145),If(pre==0,sx(local),sx(pre)))
    persist=And(initial>=100,Not(hard),Or(Not(retry),initial==145,
                                        initial==148,initial==150,initial==169))
    eligible=Or(initial==0,And(persist,Not(persistFail)))
    # Full check can preserve the result, exclude it, or force a plain reset.
    hardInv,plain=bit(3),Or(bit(2),initial==147)
    resetOK=Not(Or(resetFail,protoFail))
    first=And(eligible,Not(hardInv),Or(Not(plain),resetOK))
    second=And(first,firstLarge,resetOK)
    fits=Or(And(first,Not(firstLarge)),And(second,Not(lastLarge)))
    applied=And(fits,Not(dry))
    failure=If(resetFail,bv(-192),bv(-182))
    result=If(Not(eligible),If(And(persist,persistFail),bv(-192),initial),
            If(hardInv,bv(-182),
            If(And(Or(plain,firstLarge),Not(resetOK)),failure,
            If(firstLarge,If(lastLarge,bv(-181),bv(145)),
            If(plain,bv(147),initial)))))
    path=If(Or(plain,firstLarge),bv(3),If(persist,bv(2),bv(1)))
    requested,available=z.LShR(fee,1),z.LShR(limit,1)
    paid=If(And(path!=1,requested>available),available,requested)
    yield 'final_code',args,result
    yield 'applied',args,flag(applied)
    yield 'attempts',args,flag(first)+flag(second)
    yield 'kind',args,If(applied,path,bv(0))
    yield 'metadata',args,If(And(fits,hasMeta),If(second,bv(2),bv(1)),bv(0))
    yield 'burn',args,If(And(applied,Not(opened)),paid,bv(0))

def main():
    path, folder = map(Path,sys.argv[1:])
    data=path.read_bytes()
    image=Image(data)
    folder.mkdir(parents=True,exist_ok=True)
    specs=list(contracts())
    records={}
    for name,args,spec in specs:
        solver,n=query(image,name,args,spec)
        (folder/(name+'.smt2')).write_text('(set-logic QF_BV)\n'+solver.to_smt2())
        result=solver.check()
        print(name,n,result,flush=True)
        if result == z.sat:
            print(solver.model(),flush=True)
        demand(result==z.unsat,'contract mismatch '+name)
        a,b=image.functions[name]
        records[name]=dict(start=hex(a),instructions=(b-a)//4,terminal_guards=n,query_result=str(result))
    demand(len(records)==len(specs) and set(records)==set(image.functions),'contract coverage')
    controls={}
    # Change the terminal size failure code by one in a private byte array.
    name='final_code'
    before,after=0xf4b00513,0xf4c00513
    a,b=image.functions[name]
    pc,=[p for p in range(a,b,4) if image.word(p)==before]
    changed=bytearray(data)
    struct.pack_into('<I',changed,image.offset(pc,True),after)
    _,args,spec=next(c for c in specs if c[0]==name)
    solver,_=query(Image(changed),name,args,spec)
    demand(solver.check()==z.sat,'size failure control not detected')
    controls[name]=dict(pc=hex(pc),original=hex(before),modified=hex(after),query_result='sat')
    report=dict(elf_sha256=hashlib.sha256(data).hexdigest(),z3=z.get_version_string(),
                functions=records,negative_controls=controls)
    (folder/'results.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    main()
