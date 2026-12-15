import PoolSwapDivision

namespace XRPL.PoolDecimalMagnitude
open IouAmount (Scale Slot fit number roundWide drop depth cap recover increment)
open PoolSwapFee (digits high)
open PoolSwapTrace (units grid positive)
open PoolSwap (Amount)
open PoolDecimalUp (Modern)

variable {s : Scale} {x y : Amount} {a b x₀ t : Nat}

theorem restored {n : Nat} (e : Int) (p : n < 10^19) :
    (recover (10^depth ⟨s,.up⟩) n e).1 < 10^19 := by
  have lo := Nat.pow_le_pow_right (n := 10) (by decide) (high s)
  unfold digits at lo
  rw [recover]
  split <;> dsimp only <;> omega

theorem wide (s : Scale) (v : Slot) (h : v.q < 10^19) :
    (roundWide ⟨s,.up⟩ false v).1 < 10^19 := by
  simp only [roundWide]
  split
  · dsimp only
    split <;> split <;> decide
  split
  · exact restored _ h
  split
  next flags =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at flags
    apply restored
    unfold cap at flags
    omega
  split
  · apply restored; omega
  · apply restored
    simp only [drop]
    have hbit (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_left (hbit _) _)
    omega

theorem size (s : Scale) (n : Nat) (e : Int) (j : Bool) :
    (number ⟨s,.up⟩ false n e j).1 < 10^19 := by
  rw [number]
  split
  · exact Nat.pow_pos (by decide)
  next ne =>
    have h := (IouAmountFit.fit_bounds (Nat.pos_of_ne_zero ne) (digits s) e j).2
    have b := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 10)
      (by decide) (show digits s + 1 ≤ 19 by have := high s; omega))
    apply wide
    generalize (if IouAmount.corrected ⟨s,.up⟩ then cap+3 else cap) = limit
    unfold digits at b
    split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 10) b
    · exact b

theorem ratio (s : Scale) (a b x t : Nat) :
    (PoolSwapForward.ratio s a b x t).mantissa.natAbs < 10^19 := by
  unfold PoolSwapForward.ratio PoolSwap.divided LegacyMptNumber.divided
  simp only [PoolSwap.wrap,IouAmountFit.signed_abs]
  exact size s _ _ _

end XRPL.PoolDecimalMagnitude
