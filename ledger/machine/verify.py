"""Symbolic execution for a restricted, fail-closed RV64IM subset.
Each terminal path supplies its own guard and result. The proof query is the
disjunction of missing paths and guarded deviations from the specification.
Run with python3 verify.py entry.elf <results directory>.
"""
from pathlib import Path
import sys, struct, hashlib, json
import z3 as z

def demand(v, reason):
    if not v:
        raise ValueError(reason)

def signed(x, width):
    high = 1 << (width - 1)
    return (x ^ high) - high

def bv(n, width=64):
    return z.BitVecVal(n, width)

def low(x):
    return z.Extract(31, 0, x)

def sx(x):
    return z.SignExt(64 - x.size(), x)

# The proof is parametric in the common unsigned remainder operator.
# It suffices to prove agreement for *every* deterministic interpretation.
word32 = z.BitVecSort(32)
rem32 = z.Function('rem32',word32,word32,word32)
div32 = z.Function('div32',word32,word32,word32)

def flag(p):
    return z.If(p, bv(1), bv(0))

class Image:
    def __init__(self, data):
        self.data = data
        demand(data[:6] == b'\x7fELF\x02\x01' and struct.unpack_from('<HH',data,16)==(2,243),
               'expected a little endian RV64 executable')
        ph, sh = struct.unpack_from('<QQ', data, 32)
        pe, pn, se, sn = struct.unpack_from('<HHHH',data,54)
        self.segments, self.functions = [], {}
        for i in range(pn):
            typ, flags, offset, va, _, length, memsz, _ = struct.unpack_from('<II6Q', data, ph+i*pe)
            if typ == 1:
                demand(flags in (4,5) and length == memsz and offset+length <= len(data), 'segment')
                demand(all(va+length <= p or va >= q for p,q,_,_ in self.segments), 'overlap')
                self.segments.append((va, va+length, offset, flags))
        sections = [struct.unpack_from('<II4QII2Q',data,sh+i*se) for i in range(sn)]
        for s in sections:
            if s[1] != 2:
                continue
            strings = sections[s[6]][4]
            for j in range(s[4], s[4]+s[5], s[-1]):
                idx, info, _, _, addr, length = struct.unpack_from('<IBBHQQ',data,j)
                if info & 15 == 2 and length:
                    name = data[strings+idx:].split(b'\x00',1)[0].decode()
                    demand(name not in self.functions and length%4==0, 'symbol')
                    self.functions[name] = addr, addr+length

    def offset(self, addr, executable):
        demand(addr%4==0, 'alignment')
        for p,q,o,flags in self.segments:
            if p <= addr and addr+4 <= q and flags == (5 if executable else 4):
                return o + addr - p
        raise ValueError('unexpected access '+hex(addr))

    def word(self, addr, executable=True):
        return struct.unpack_from('<I', self.data, self.offset(addr,executable))[0]

def paths(image, name, args):
    start, end = image.functions[name]
    regs = [bv(0)] + [z.BitVec(f'init_{i}',64) for i in range(1,32)]
    regs[10:10+len(args)] = args
    pending = [(start,regs,z.BoolVal(True),frozenset())]
    visited, out = set(), []
    while pending:
        pc, r, guard, seen = pending.pop()
        guard = z.simplify(guard)
        if z.is_false(guard):
            continue
        demand(start <= pc < end and pc not in seen, 'loop or function escape')
        seen = seen | {pc}
        visited.add(pc)
        w = image.word(pc)
        op, rd, f, rs, rt, k = w&127,(w>>7)&31,(w>>12)&7,(w>>15)&31,(w>>20)&31,w>>25
        a,b = r[rs],r[rt]
        imm = signed(w>>20,12)
        nxt, value = pc+4, None
        if w == 0x8067:  # ret, stop at the boundary before return to caller
            out.append((guard,r[10]))
            continue
        if op == 0x63:
            cond = {0:a==b, 1:a!=b, 4:a<b, 5:a>=b, 6:z.ULT(a,b), 7:z.UGE(a,b)}[f]
            disp = (w>>31)<<12 | ((w>>7)&1)<<11 | ((w>>25)&63)<<5 | ((w>>8)&15)<<1
            pending.append((pc+signed(disp,13),r,z.And(guard,cond),seen))
            guard = z.And(guard,z.Not(cond))
        elif op == 0x6f and rd == 0:
            disp = (w>>31)<<20 | ((w>>12)&255)<<12 | ((w>>20)&1)<<11 | ((w>>21)&1023)<<1
            nxt = pc + signed(disp,21)
        elif op == 0x37:
            value = bv(signed(w & 0xfffff000,32))
        elif op == 3 and f == 3:  # ld from a fixed, aligned read-only location
            addr = z.simplify(a+imm)
            demand(z.is_bv_value(addr) and addr.as_long()%8==0, 'constant doubleword address')
            p = addr.as_long()
            demand(any(lo<=p and p+8<=hi and flags==4 for lo,hi,_,flags in image.segments),
                   'constant doubleword bounds')
            value = bv(image.word(p,False) | (image.word(p+4,False)<<32))
        elif op == 3 and f == 2:  # lw
            addr = z.simplify(a+imm)
            demand(z.is_bv_value(addr), 'nonconstant load address')
            value = sx(bv(image.word(addr.as_long(),False),32))
        elif op == 0x13:
            if f in (1,5):
                demand(w>>26==0 or (f==5 and w>>26==16),'shift')
                sh = (w>>20)&63
                value = a << sh if f==1 else (a>>sh if w>>26==16 else z.LShR(a,sh))
            else:
                value = {0:a+imm, 2:flag(a<imm), 3:flag(z.ULT(a,imm)),
                         4:a^imm, 6:a|imm, 7:a&imm}[f]
        elif op == 0x1b and f == 0:
            value = sx(low(a+imm))
        elif op == 0x1b and f == 5 and k==0:
            value = sx(z.LShR(low(a),rt))
        elif op == 0x33 and k==0:
            value = {0:a+b, 2:flag(a<b), 3:flag(z.ULT(a,b)), 4:a^b,
                     5:z.LShR(a,b&63), 6:a|b, 7:a&b}[f]
        elif op == 0x33 and k==1 and f==0:
            value = a*b
        elif op == 0x1b and f==5 and k==32:
            value = sx(low(a)>>rt)
        elif op == 0x3b and k==1 and f==5:
            value = sx(div32(low(a),low(b)))
        elif op == 0x33 and k==32 and f==0:
            value = a-b
        elif op == 0x3b and k==32 and f==0:
            value = sx(low(a-b))
        elif op == 0x3b and k==1 and f==7:
            value = sx(rem32(low(a),low(b)))
        else:
            raise ValueError(f'unsupported {pc:x}: {w:08x}')
        if value is not None:
            demand((10 <= rd <= 17 or 5 <= rd <= 7 or 28 <= rd <= 31) and value.size()==64, f'write outside caller temporaries {name} {pc:x} rd {rd} value {value.size()}')
            r = r.copy()
            r[rd] = z.simplify(value)
        pending.append((nxt,r,guard,seen))
    demand(visited == set(range(start,end,4)) and out, 'unvisited instructions')
    return out

def contracts():
    bins = [10,20,30,60,90,120]
    sec = z.BitVec('sec',64)
    yield 'valid',[sec],flag(z.Or([sec==d for d in bins]))
    r,t,p,n = z.BitVecs('resolution time prior seq',32)
    agree = z.Bool('agree')
    expected = bv(30)
    for i,d in enumerate(bins):
        on_agree = z.If(z.URem(n,8)==0,bv(bins[max(i-1,0)]),bv(d))
        expected = z.If(r==d,z.If(agree,on_agree,bv(bins[min(i+1,5)])),expected)
    yield 'next_res',[sx(r),flag(agree),sx(n)],expected
    shifted = t + z.UDiv(r,2)
    rounded = z.If(z.Or(r==0,t==0),t,shifted-rem32(shifted,r))
    yield 'rounded',[sx(t),sx(r)],sx(rounded)
    effective = z.If(t==0,t,z.If(z.UGT(rounded,p+1),rounded,p+1))
    yield 'effective',[sx(t),sx(r),sx(p)],sx(effective)
    x,y = z.BitVecs('x y',64)
    X,Y = z.SignExt(1,x),z.SignExt(1,y)
    for name,exact in [('add',X+Y),('sub',X-Y)]:
        in_range = z.And(exact >= -(1<<63),exact < (1<<63))
        yield name+'_fits',[x,y],flag(in_range)
        yield name+'_value',[x,y],z.If(in_range,z.Extract(63,0,exact),bv(0))
    at,bt = z.BitVecs('at bt',1)
    av,bv0 = z.BitVecs('av bv',32)
    a,b = z.Concat(at,av), z.Concat(bt,bv0)
    for op,cond in [('lt',z.ULT(a,b)),('eq',a==b),('le',z.ULE(a,b)),
                    ('gt',z.UGT(a,b)),('ge',z.UGE(a,b))]:
        yield 'proxy_'+op,[z.ZeroExt(63,at),sx(av),z.ZeroExt(63,bt),sx(bv0)],flag(cond)
    c = z.BitVec('code',32)
    for name,l,h in [('local_error',-399,-300),('malformed',-299,-200),
                     ('failure',-199,-100),('retry',-99,-1),('success',0,0),('claim',100,2**31-1)]:
        yield name,[sx(c)],flag(z.And(c>=l,c<=h))

def query(image,name,args,expected):
    exits = paths(image,name,args)
    missing = z.Not(z.Or([cond for cond,_ in exits]))
    bad = z.Or([z.And(cond,actual!=expected) for cond,actual in exits])
    solver = z.SolverFor('QF_UFBV')
    solver.set(timeout=60000)
    solver.add(z.Or(missing,bad))
    return solver,len(exits)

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
    for name,before,after in [('effective',0x0016061b,0x0026061b),
                              ('claim',0x06452513,0x06552513),
                              ('next_res',0x00767613,0x00367613)]:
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
    print('All contracts closed. All three changes detected.')
if __name__=='__main__':
    main()
