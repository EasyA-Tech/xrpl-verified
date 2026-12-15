"""Emit all four expected RV64 return terms from the field contracts."""
from pathlib import Path
import sys, z3 as z
from check_fields import equations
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
    out=['/- Regenerated from check_fields.py by field_terms.py. -/',
         'namespace XRPL.FieldTerms','']
    order='old new same deleted missing active v11 v12 kind prior post diff tag depth native mpt neg scale value children'.split()
    for name,regs,expected in equations():
        demand(expected.size()==64 and all(r.size()==64 for r in regs),'ABI widths')
        free={}
        expr=emit(expected,free)
        demand(set(free)<=set(order),'variable order')
        args=' '.join(f'({n} : {free[n]})' for n in order if n in free)
        out.extend([f'def {name} {args} : BitVec 64 :=','  '+expr,''])
    out+=['theorem delta (old new same : Bool) :',
          '    field_delta old new same = 1 ↔ old ≠ new ∨ (old = true ∧ new = true ∧ same = false) := by',
          '  cases old <;> cases new <;> cases same <;> decide','','end XRPL.FieldTerms','']
    return 'import Std\n\n'+'\n'.join(out)
if __name__=='__main__':
    Path(sys.argv[1]).write_text(generate())
