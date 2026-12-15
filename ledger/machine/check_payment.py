"""Independent priority tables and transfer postconditions for the Payment harness."""
import hashlib, json, sys, struct
from pathlib import Path
import z3 as z
from verify import Image, query, paths, flag, sx, bv, demand
from z3 import And, Or, Not, If, Extract

def choose(rules,otherwise=0):
    val=bv(otherwise) if isinstance(otherwise,int) else otherwise
    for test,result in reversed(rules):
        val=If(test,bv(result) if isinstance(result,int) else result,val)
    return val

def phase_contracts():
    w=z.BitVec('observation',64)
    flags,creds,pathsN,longest,sDomain,dDomain=z.BitVecs('flags cred count longest srcErr dstErr',32)
    def b(i):return Extract(i,i,w)==1
    noDirect,partial,limit,sponsor=[Extract(i,i,flags)==1 for i in range(16,20)]
    native,sourceNative,mpt,sv2=b(9),b(10),b(18),b(4)
    xrp=And(native,sourceNative)
    simple=Or(xrp,And(mpt,Not(sv2)))
    anyPaths,domain,maxSet,minimum=b(29),b(32),b(33),b(37)
    same=And(Not(b(34)),b(35))
    yield 'features',[w],flag(And(Or(Not(b(30)),b(0)),Or(Not(domain),b(1))))
    yield 'flag_mask',[w],If(And(mpt,Not(sv2)),bv(0x3ffdffff),bv(0x3ff0ffff))
    yield 'flight',[w,sx(flags),sx(creds)],choose([
        (And(mpt,Not(b(3))),-273),
        (And(sponsor,Not(b(2))),-273),
        (And(sponsor,Or(noDirect,partial,limit)),-276),
        (And(sponsor,Or(maxSet,anyPaths)),-277),
        (And(sponsor,Not(native)),-298),
        (And(Not(sv2),mpt,anyPaths),-299),
        (And(b(5),domain,b(36)),-299),
        (And(Not(sv2),If(mpt,b(12),b(19))),-299),
        (Not(And(b(25),b(26))),-298),
        (b(34),-278),
        (Or(b(20),And(maxSet,b(21))),-298),
        (If(sv2,Or(b(13),b(14)),Or(b(15),b(16))),-297),
        (And(same,b(17),Not(anyPaths)),-275),
        (And(xrp,maxSet),-287),
        (And(simple,anyPaths),-284),
        (And(xrp,partial),-285),
        (And(simple,limit),-288),
        (And(simple,noDirect),-286),
        (And(minimum,Or(Not(partial),Not(b(27)),b(22),b(11),b(23))),-298),
        (And(b(6),anyPaths,Not(b(28))),-291)
    ],sx(creds))
    missing=Not(b(38))
    tooLong=And(Or(anyPaths,maxSet,Not(native)),Or(z.UGT(pathsN,6),z.UGT(longest,8)))
    batch=And(b(46),b(8))
    def permit(owner,code):return Or(owner,code==0,code==148)
    srcOk=permit(b(41),sDomain)
    dstOk=If(same,srcOk,permit(And(Not(b(34)),Not(b(41)),b(42)),dDomain))
    current=And(b(39),srcOk,dstOk)
    legacy=And(b(44),Or(same,b(45)))
    yield 'claim',[w,sx(flags),sx(creds),sx(pathsN),sx(longest),sx(sDomain),sx(dDomain)],choose([
        (And(missing,Not(native)),124),
        (And(missing,partial,b(43)),-393),
        (And(missing,partial,batch),-177),
        (And(missing,b(24),Not(sponsor)),125),
        (And(Not(missing),sponsor),200),
        (And(Not(missing),b(40),Not(b(31))),143),
        (And(tooLong,b(43)),-397),
        (And(tooLong,batch),-176),
        (creds!=0,sx(creds)),
        (And(domain,Not(If(b(7),current,legacy))),139)
    ])
    yield 'single',[w],choose([(And(b(2),b(3)),0),(Not(b(5)),-196),(b(20),-188)])
    yield 'deposit',[w,sx(creds),sx(dDomain)],choose([
        (And(b(0),creds!=0),sx(creds)),(And(b(0),b(4)),148),
        (And(b(6),b(24),Not(b(5)),Not(b(1))),If(b(0),sx(dDomain),bv(139)))
    ])

def native_contracts():
    args=z.BitVecs('prior src dst amount reserve fee base context',64)
    prior,src,dst,amount,reserve,fee,base,w=args
    payer,exists,pseudo,spent=[Extract(i,i,w)==1 for i in (0,1,2,16)]
    result=sx(Extract(63,32,w))
    cost=amount+If(And(payer,fee>reserve),fee,reserve)
    authNeeded=Or(dst>base,amount>base)
    ok=And(exists,prior>=cost,Not(pseudo))
    call=And(ok,authNeeded)
    success=And(ok,Or(Not(authNeeded),result==0))
    yield 'native_code',args,choose([(Not(exists),-192),(prior<cost,104),(pseudo,139),(authNeeded,result)])
    yield 'native_src',args,If(success,src-amount,src)
    yield 'native_dst',args,If(success,dst+amount,dst)
    yield 'native_password',args,flag(And(spent,Not(success)))
    yield 'native_auth',args,flag(call)

def main():
    path,folder=map(Path,sys.argv[1:])
    data=path.read_bytes()
    image=Image(data)
    folder.mkdir(parents=True,exist_ok=True)
    records={}
    controls={}
    for name,args,spec in list(phase_contracts())+list(native_contracts()):
        solver,n=query(image,name,args,spec)
        (folder/(name+'.smt2')).write_text('(set-logic QF_BV)\n'+solver.to_smt2())
        result=solver.check()
        print(name,n,result,flush=True)
        if result==z.sat:print(solver.model(),flush=True)
        demand(result==z.unsat,'contract mismatch '+name)
        a,b=image.functions[name]
        records[name]=dict(start=hex(a),instructions=(b-a)//4,terminal_guards=n,query_result=str(result))
        for fn,original,changed in [('native_code',0x06800513,0x06900513),
                                    ('native_dst',0x00d82533,0x00c82533),
                                    ('single',0xf3c00513,0xf3d00513)]:
            if fn!=name:continue
            pc,=[i for i in range(a,b,4) if image.word(i)==original]
            modified=bytearray(data)
            struct.pack_into('<I',modified,image.offset(pc,True),changed)
            check,_=query(Image(modified),name,args,spec)
            demand(check.check()==z.sat,'negative control failed')
            controls[name]=dict(pc=hex(pc),original=hex(original),modified=hex(changed),query_result='sat')
    demand(set(records)==set(image.functions),'contract coverage')
    report=dict(elf_sha256=hashlib.sha256(data).hexdigest(),z3=z.get_version_string(),functions=records,
                negative_controls=controls)
    (folder/'results.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
