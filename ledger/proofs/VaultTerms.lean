import Std

/- Regenerated from check_vault.py by vault_terms.py. -/
namespace XRPL.VaultTerms

def vault_gap (sub : BitVec 32) (red : BitVec 32) : BitVec 64 :=
  (if ((!(BitVec.ult (red.zeroExtend 64) ((sub.zeroExtend 64) + 180#64))) && (BitVec.ult (red.zeroExtend 64) ((sub.zeroExtend 64) + 946708560#64))) then 1#64 else 0#64)

def vault_expired (now : BitVec 32) (hasSub : Bool) (sub : BitVec 32) (inclusive : Bool) : BitVec 64 :=
  (if (hasSub && (if inclusive then (!(BitVec.ult now sub)) else (BitVec.ult sub now))) then 1#64 else 0#64)

def vault_phase (now : BitVec 32) (hasKind : Bool) (kind : BitVec 8) (hasSub : Bool) (sub : BitVec 32) (hasRed : Bool) (red : BitVec 32) : BitVec 64 :=
  (if (!(hasKind && (kind == 1#8))) then 0#64 else (if (!(hasSub && (BitVec.ult sub now))) then 1#64 else (if (hasRed && (!(BitVec.ult now red))) then 3#64 else 2#64)))

def vault_present (present : Bool) (native : Bool) (fix : Bool) (sender : Bool) (nominal : Bool) (paid : Bool) (value : BitVec 64) (charge : BitVec 64) : BitVec 64 :=
  (if (present && ((!(native && (fix || (sender && nominal)))) || ((if (native && (if fix then paid else (sender && nominal))) then (value + charge) else value) != 0#64))) then 1#64 else 0#64)

def vault_delta (present : Bool) (native : Bool) (fix : Bool) (sender : Bool) (nominal : Bool) (paid : Bool) (value : BitVec 64) (charge : BitVec 64) : BitVec 64 :=
  (if present then (if (native && (if fix then paid else (sender && nominal))) then (value + charge) else value) else 0#64)

def vault_remove (tx : BitVec 16) (enforce : Bool) (found : Bool) (issued : BitVec 64) (total : BitVec 64) (available : BitVec 64) : BitVec 64 :=
  (if (if ((tx == 67#16) && found) then ((issued == 0#64) && (total == 0#64) && (available == 0#64)) else (!enforce)) then 1#64 else 0#64)

theorem missing (native fix sender nominal paid : Bool) (value charge : BitVec 64) :
    vault_present false native fix sender nominal paid value charge = 0 ∧
    vault_delta false native fix sender nominal paid value charge = 0 := ⟨rfl,rfl⟩

end XRPL.VaultTerms
