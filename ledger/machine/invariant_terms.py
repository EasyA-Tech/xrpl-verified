"""Emit all five expected RV64 return terms from the invariant contracts."""
from pathlib import Path
import sys, z3 as z
from check_invariant import equations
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
    a,b=v
    if op in ['bvsge','bvsle','bvslt','bvsgt']:
        if op in ['bvsge','bvsgt']:
            a,b=b,a
        rel='sle' if op.endswith('e') else 'slt'
        return f'(BitVec.{rel} {a} {b})'
    sig={'=':'==','distinct':'!=','bvadd':'+','bvsub':'-'}[op]
    return f'({a} {sig} {b})'

def generate():
    out=['/- Regenerated from check_invariant.py by invariant_terms.py. -/',
         'namespace XRPL.InvariantTerms','']
    order='prior fee auth bad absent t x v b deleted u y w c'.split()
    for name,regs,expected in equations():
        demand(expected.size()==64 and all(r.size()==64 for r in regs),'ABI widths')
        free={}
        expr=emit(expected,free)
        demand(set(free)<=set(order),'variable order')
        args=' '.join(f'({n} : {free[n]})' for n in order if n in free)
        out.extend([f'def {name} {args} : BitVec 64 :=','  '+expr,''])
    out+=['theorem parts (prior : BitVec 128) (absent : Bool) (t : BitVec 16) (x : Bool)',
          '    (v b : BitVec 64) (deleted : Bool) (u : BitVec 16) (y : Bool) (w c : BitVec 64) :',
          '    inv_high prior absent t x v b deleted u y w c ++',
          '      inv_low prior absent t x v b deleted u y w c =',
          '    '+emit(equations()[-1][2].arg(0),{})+' := by',
          '  unfold inv_high inv_low BitVec.extractLsb',
          "  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]",
          "  exact BitVec.extractLsb'_eq_self",'','end XRPL.InvariantTerms','']
    return '\n'.join(out)
if __name__=='__main__':
    Path(sys.argv[1]).write_text(generate())
