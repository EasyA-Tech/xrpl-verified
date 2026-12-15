import PoolRVPath

namespace XRPL.PoolRVBounds
open PoolRV PoolRVPath PoolPostWords
open MptEndpoint (ceiling)

variable {a b c : Nat}

theorem natural (h : a ≤ ceiling) : (word a).toInt = (a : Int) := by
  have l : a < 2^64 := by unfold ceiling at h; omega
  exact (represent (w := word a) h (by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l])).2

theorem upper (h : b ≤ ceiling) : (bound - word b).toInt = ((ceiling-b:Nat):Int) :=
  (subtraction (Nat.sub_add_cancel h) (Nat.le_refl ceiling)).2

theorem lower (h : b ≤ ceiling) : (bound + word b + 1).toInt ≤ 0 := by
  unfold ceiling at h
  have u : (bound + word b + 1).toNat = 2^63+b := by
    rw [BitVec.toNat_add,BitVec.toNat_add,word,BitVec.toNat_ofNat]
    have hi : bound.toNat = 2^63-1 := by decide
    have one : (1 : W).toNat = 1 := rfl
    rw [hi,one]
    omega
  rw [BitVec.toInt_eq_toNat_cond,u,if_neg (by omega)]
  omega

def ok (flag value : Code) (a b c : Nat) :=
  eval flag (word a) (word b) = some 1 ∧
    ∃ r, eval value (word a) (word b) = some r ∧ represents r c

theorem checked_add (h : a+b = c) (l : c ≤ ceiling) : ok addFits addValue a b c := by
  have ha := natural (a := a) (by omega)
  have hb := natural (a := b) (by omega)
  have u := upper (b := b) (by omega)
  have z := add_path (word a) (word b) (by omega) (by omega)
  exact ⟨z.1,_,z.2,addition h l⟩

theorem checked_sub (h : c+b = a) (l : a ≤ ceiling) : ok subFits subValue a b c := by
  have ha := natural l
  have hb := natural (a := b) (by omega)
  have u := lower (b := b) (by omega)
  have z := sub_path (word a) (word b) (by omega) (by omega)
  exact ⟨z.1,_,z.2,subtraction h l⟩

end XRPL.PoolRVBounds
