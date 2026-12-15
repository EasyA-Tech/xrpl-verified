"""Emit Lean terms from the six vault ABI contracts."""
from pathlib import Path
import sys
from check_vault import equations
from verify import demand
from field_terms import emit

def generate():
    out=['/- Regenerated from check_vault.py by vault_terms.py. -/',
         'namespace XRPL.VaultTerms','']
    order='now hasKind kind hasSub sub hasRed red inclusive present native fix sender nominal paid value charge tx enforce found issued total available'.split()
    for name,regs,expected in equations():
        demand(expected.size()==64 and all(r.size()==64 for r in regs),'ABI widths')
        free={}
        expr=emit(expected,free)
        demand(set(free)<=set(order),'variable order')
        args=' '.join(f'({n} : {free[n]})' for n in order if n in free)
        out.extend([f'def {name} {args} : BitVec 64 :=','  '+expr,''])
    out+=['theorem missing (native fix sender nominal paid : Bool) (value charge : BitVec 64) :',
          '    vault_present false native fix sender nominal paid value charge = 0 ∧',
          '    vault_delta false native fix sender nominal paid value charge = 0 := ⟨rfl,rfl⟩',
          '','end XRPL.VaultTerms','']
    return 'import Std\n\n'+'\n'.join(out)
if __name__=='__main__':
    Path(sys.argv[1]).write_text(generate())
