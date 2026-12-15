import Consensus

/- The decision wrappers use 16-bit counts. Compare the inlined 32-bit
   DIVUW calculation with the size_t expression on nonzero peer counts. -/
namespace XRPL.DecisionWidth
open XRPL.Consensus

def adjust32 (x : BitVec 16) (self : Bool) : BitVec 32 :=
  x.zeroExtend 32 + (if self then 1 else 0)

def percent32 (a n : BitVec 16) (self : Bool) :=
  (100 : BitVec 32) * adjust32 a self / adjust32 n self

def adjust64 (x : BitVec 16) (self : Bool) : BitVec 64 :=
  x.zeroExtend 64 + (if self then 1 else 0)

def percent64 (a n : BitVec 16) (self : Bool) :=
  (adjust64 a self * (100 : BitVec 64)) / adjust64 n self

theorem adjust32_exact (x : BitVec 16) (b : Bool) :
    (adjust32 x b).toNat = x.toNat + b.toNat := by
  have := x.isLt
  cases b <;> simp [adjust32,BitVec.toNat_add,BitVec.toNat_setWidth] <;> omega

theorem adjust64_exact (x : BitVec 16) (b : Bool) :
    (adjust64 x b).toNat = x.toNat + b.toNat := by
  have := x.isLt
  cases b <;> simp [adjust64,BitVec.toNat_add,BitVec.toNat_setWidth] <;> omega

theorem positive_divisor (n : BitVec 16) (b : Bool) (h : n.toNat > 0) :
    (adjust32 n b).toNat > 0 ∧ (adjust64 n b).toNat > 0 := by
  rw [adjust32_exact,adjust64_exact]
  omega

theorem percent_exact (a n : BitVec 16) (b : Bool) :
    let p := (a.toNat + b.toNat)*100 / (n.toNat + b.toNat)
    (percent32 a n b).toNat = p ∧ (percent64 a n b).toNat = p ∧ p ≤ 6553600 := by
  have h : (a.toNat + b.toNat)*100 ≤ 6553600 := by
    have := a.isLt
    cases b <;> simp <;> omega
  simp only [percent32,percent64,BitVec.toNat_udiv,BitVec.toNat_mul,adjust32_exact,
    adjust64_exact,show (100 : BitVec 32).toNat = 100 by rfl,
    show (100 : BitVec 64).toNat = 100 by rfl,Nat.mul_comm 100]
  rw [Nat.mod_eq_of_lt (show (a.toNat + b.toNat)*100 < 2^32 by omega),
      Nat.mod_eq_of_lt (show (a.toNat + b.toNat)*100 < 2^64 by omega)]
  exact ⟨rfl,rfl,Nat.le_trans (Nat.div_le_self _ _) h⟩

def reached32 (a n : BitVec 16) (b late stalled : Bool) :=
  if n.toNat = 0 then late
  else if stalled then true else decide ((80 : BitVec 32) ≤ percent32 a n b)

theorem reached32_iff (a n : BitVec 16) (b late stalled : Bool) :
    reached32 a n b late stalled = true ↔ reachedSpec a.toNat n.toNat b late stalled := by
  rw [← reached_iff]
  have h := (percent_exact a n b).1
  unfold reached32 checkReached
  by_cases z : n.toNat = 0
  · simp [z]
  · have := positive_divisor n b (by omega)
    cases b <;> simp [z,BitVec.le_def,h]

#print axioms reached32_iff
#print axioms percent_exact
end XRPL.DecisionWidth
