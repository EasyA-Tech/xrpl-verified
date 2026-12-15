import PoolRVBranches

namespace XRPL.PoolRVLimits
open PoolRV

def fits (n : Int) := -(2^63) ≤ n ∧ n < 2^63
instance (n : Int) : Decidable (fits n) := by unfold fits; infer_instance

theorem range (x : W) : fits x.toInt := ⟨BitVec.le_toInt x,BitVec.toInt_lt⟩

theorem reduce {x : Int} (h : fits x) : x.bmod (2^64) = x := by
  unfold fits at h
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem hiPos (b : W) (p : 0 < b.toInt) : (bound-b).toInt = 2^63-1-b.toInt := by
  have eq : bound.toInt = 2^63-1 := by decide
  have h := range b
  unfold fits at h
  rw [BitVec.toInt_sub,eq,reduce (by unfold fits; omega)]

theorem loNeg (b : W) (p : b.toInt < 0) : (bound-b+1).toInt = -(2^63)-b.toInt := by
  have eq : bound.toNat = 2^63-1 := by decide
  have l : b.toNat < 2^64 := b.isLt
  rw [BitVec.toInt_eq_toNat_cond] at p
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_add,BitVec.toNat_sub,eq,
    show (1:W).toNat = 1 by rfl,BitVec.toInt_eq_toNat_cond b]
  split at p <;> split <;> omega

theorem loPos (b : W) (p : 0 < b.toInt) : (bound+b+1).toInt = -(2^63)+b.toInt := by
  have eq : bound.toNat = 2^63-1 := by decide
  have l : b.toNat < 2^64 := b.isLt
  rw [BitVec.toInt_eq_toNat_cond] at p
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_add,BitVec.toNat_add,eq,
    show (1:W).toNat = 1 by rfl,BitVec.toInt_eq_toNat_cond b]
  split at p <;> split <;> omega

theorem hiNeg (b : W) (p : b.toInt < 0) : (b+bound).toInt = b.toInt+(2^63-1) := by
  have eq : bound.toInt = 2^63-1 := by decide
  have h := range b
  unfold fits at h
  rw [BitVec.toInt_add,eq,reduce (by unfold fits; omega)]

end XRPL.PoolRVLimits
