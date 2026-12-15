import PoolDecimalDivide

namespace XRPL.PoolDecimalSize
open IouAmount (Scale Slot fit number roundWide drop increment depth corrected nonempty cap)
open PoolSwapFee (digits high)
open PoolSwap (Amount plus wrap)
open PoolDecimalUp

variable {s : Scale} {x y : Amount}

theorem wide (s : Scale) (a : Slot) (h : a.q ≤ 10^19) :
    (roundWide ⟨s,.down⟩ false a).1 ≤ 10^22 := by
  simp only [roundWide,increment,Bool.false_and,Bool.not_false,if_true]
  split
  · exact show cap ≤ 10^22 by decide
  · unfold IouAmount.recover
    split <;> dsimp only <;> omega

theorem fit_size (n : Nat) (e : Int) (sticky : Bool) (s : Scale) :
    (number ⟨s,.down⟩ false n e sticky).1 ≤ 10^22 := by
  rw [number]
  split
  · exact Nat.zero_le _
  next z =>
    have h := (IouAmountFit.fit_bounds (Nat.pos_of_ne_zero z) (digits s) e sticky).2
    have u := Nat.pow_le_pow_right (n := 10) (by decide)
      (show digits s+1 ≤ 19 by have := high s; omega)
    have v := Nat.le_trans (Nat.le_of_lt h) u
    apply wide
    generalize (if corrected ⟨s,.down⟩ then cap+3 else cap) = bound
    unfold digits at v
    split
    · exact Nat.le_trans (Nat.div_le_self _ 10) v
    · exact v

theorem add (s : Scale) (p : 0 ≤ x.mantissa) (q : 0 ≤ y.mantissa) :
    (IouAmount.addNumbers ⟨s,.down⟩ x y).1 ≤ 10^22 := by
  simp only [IouAmount.addNumbers,Int.not_lt.mpr p,Int.not_lt.mpr q,decide_false,if_true]
  split <;> exact fit_size _ _ _ s

theorem sum (s : Scale) (p : 0 ≤ x.mantissa) (q : 0 ≤ y.mantissa)
    (a : x.mantissa.natAbs ≤ 10^22) (b : y.mantissa.natAbs ≤ 10^22) :
    (plus ⟨s,.down⟩ x y).mantissa.natAbs ≤ 10^22 := by
  rw [plus]
  split
  · exact a
  split
  · exact b
  split
  · exact Nat.zero_le _
  simp only [wrap,IouAmountFit.signed_abs]
  split
  · exact add s q p
  · exact add s p q

theorem norm (m : Modern s) {n : Nat} (p : 0 < n) (r : n < 10^digits s) (e : Int) :
    let z := PoolSwapScale.norm s n e
    10^18 ≤ z.mantissa.natAbs ∧ z.mantissa.natAbs ≤ 10^22 ∧ e - 18 ≤ z.exponent := by
  have h := PoolSwapScale.narrow p r
  have d : digits s = 18 := by rcases m with rfl|rfl <;> rfl
  obtain ⟨lo,hi⟩ := IouAmountFit.floor_bounds p
  let k := IouAmount.floorLog n
  have l := Nat.mul_le_mul_right (10^(digits s-k)) lo
  have u := Nat.mul_lt_mul_of_pos_right hi (show 0 < 10^(digits s-k) by exact Nat.pow_pos (by decide))
  rw [←Nat.pow_add,show IouAmount.floorLog n + (digits s-k) = 18 by unfold k; omega] at l
  rw [←Nat.pow_add,show IouAmount.floorLog n + 1 + (digits s-k) = 19 by unfold k; omega] at u
  simp only [PoolSwapScale.norm,PoolSwapFee.lift,PoolSwapFee.embed,show ∀ n : Nat, (n:Int).natAbs = n by intro n; rfl]
  unfold k at l u
  omega

end XRPL.PoolDecimalSize
