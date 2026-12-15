"""Emit all six expected RV64 return terms from the guard contracts."""
from pathlib import Path
import sys, z3 as z
from check_guards import equations
from verify import demand

def emit(t,free):
    if z.is_bv_value(t):
        return f'{t.as_long()}#{t.size()}'
    if z.is_const(t):
        name=str(t)
        kind='Bool' if z.is_bool(t) else f'BitVec {t.size()}'
        demand(name.isidentifier() and free.setdefault(name,kind)==kind, 'variable')
        return name
    op=t.decl().name()
    v=[emit(x,free) for x in t.children()]
    if op in ('and','or'):
        demand(len(v)>=2,op)
        return '('+(' && ' if op=='and' else ' || ').join(v)+')'
    if op=='if':
        a,b,c=v
        return f'(if {a} then {b} else {c})'
    if op=='not':
        a,=v
        return f'(!{a})'
    if op=='bvneg':
        a,=v
        return f'(-{a})'
    if op=='sign_extend':
        a,=v
        return f'({a}.signExtend {t.size()})'
    if op=='extract':
        a,=v
        h,l=t.params()
        return f'({a}.extractLsb {h} {l})'
    if op=='zero_extend':
        a,=v
        return f'({a}.zeroExtend {t.size()})'
    a,b=v
    if op=='bvult':
        return f'(BitVec.ult {a} {b})'
    if op in ['bvsge','bvsle','bvslt','bvsgt']:
        if op in ['bvsge','bvsgt']:
            a,b=b,a
        rel='sle' if op.endswith('e') else 'slt'
        return f'(BitVec.{rel} {a} {b})'
    sig={'=':'==','distinct':'!=','bvadd':'+','bvsub':'-','bvand':'&&&'}[op]
    return f'({a} {sig} {b})'

def generate():
    out=['/- Regenerated from check_guards.py by guard_terms.py. -/',
         'namespace XRPL.GuardTerms','']
    order='prior fix absent t ml mh badOld a b u ml2 mh2 badNew has c d n seq flags height ps regular permitted success vault lending'.split()
    for name,regs,expected in equations():
        demand(expected.size()==64 and all(r.size()==64 for r in regs),'ABI widths')
        free={}
        expr=emit(expected,free)
        demand(set(free)<=set(order),'variable order')
        args=' '.join(f'({n} : {free[n]})' for n in order if n in free)
        out.extend([f'def {name} {args} : BitVec 64 :=','  '+expr,''])
    out+=['theorem count_width (absent : Bool) (u : BitVec 16) (n : BitVec 32) :',
          '    (create_count absent u n).extractLsb 63 32 = 0 := by',
          '  unfold create_count','  bv_decide','','end XRPL.GuardTerms','']
    return 'import Std\n\n'+'\n'.join(out)
if __name__=='__main__':
    Path(sys.argv[1]).write_text(generate())
