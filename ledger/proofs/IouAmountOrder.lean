import IouAmountFit

namespace XRPL.IouAmountOrder
open IouAmount IouAmountFit

variable {x y z : Amount}

/-- Integer multiples of 10^-96, used only for comparing and specifying values. -/
def units (x : Amount) : Int := x.mantissa * (10:Int)^(x.exponent+96).toNat

def mag (x : Amount) : Nat := x.mantissa.natAbs * 10^(x.exponent+96).toNat

theorem pos (a : 0 < x.mantissa) : units x = (mag x : Int) ∧ 0 < units x := by
  constructor
  · simp [units,mag,Int.natCast_pow,Int.natAbs_of_nonneg (Int.le_of_lt a)]
  · exact Int.mul_pos a (Int.pow_pos (by decide))

theorem neg_units (a : x.mantissa < 0) : units x = -(mag x : Int) ∧ units x < 0 := by
  constructor
  · simp [units,mag,Int.natCast_pow,Int.ofNat_natAbs_of_nonpos (Int.le_of_lt a), Int.neg_mul]
  · exact Int.mul_neg_of_neg_of_pos a (Int.pow_pos (by decide))

theorem zero_units (a : x.mantissa = 0) : units x = 0 := by simp [units,a]

theorem sign (x : Amount) : (units x < 0 ↔ x.mantissa < 0) ∧
    (0 < units x ↔ 0 < x.mantissa) ∧ (units x = 0 ↔ x.mantissa = 0) := by
  rcases Int.lt_trichotomy x.mantissa 0 with h|h|h
  · have := (neg_units h).2; omega
  · have := zero_units h; omega
  · have := (pos h).2; omega

theorem normalized (h : Normal x) (m : x.mantissa ≠ 0) :
    10^15 ≤ x.mantissa.natAbs ∧ x.mantissa.natAbs < 10^16 ∧
    -96 ≤ x.exponent ∧ x.exponent ≤ 80 := by
  rcases h with h|h
  · subst x; contradiction
  · exact h

theorem mag_lt (h : Normal x) (k : Normal y) (a : x.mantissa ≠ 0)
    (b : y.mantissa ≠ 0) (e : x.exponent < y.exponent) : mag x < mag y := by
  have hx := normalized h a
  have hy := normalized k b
  have e' : (x.exponent+96).toNat + 1 ≤ (y.exponent+96).toNat := by omega
  calc
    mag x < 10^16 * 10^(x.exponent+96).toNat :=
      Nat.mul_lt_mul_of_pos_right hx.2.1 (Nat.pow_pos (by decide))
    _ = 10^15 * 10^((x.exponent+96).toNat+1) := by rw [←Nat.pow_add,←Nat.pow_add]; congr 1; omega
    _ ≤ mag y := Nat.mul_le_mul hy.1 (Nat.pow_le_pow_right (by decide) e')

theorem same_exp (e : x.exponent = y.exponent) :
    units x < units y ↔ x.mantissa < y.mantissa := by
  unfold units
  rw [e]
  have p : 0 < (10:Int)^(y.exponent+96).toNat := Int.pow_pos (by decide)
  constructor
  · intro h
    by_cases a : x.mantissa < y.mantissa
    · exact a
    · have := Int.mul_le_mul_of_nonneg_right (Int.not_lt.mp a) (Int.le_of_lt p)
      omega
  · exact fun a => Int.mul_lt_mul_of_pos_right a p

theorem lt_iff (h : Normal x) (k : Normal y) : lt x y = true ↔ units x < units y := by
  have sx := sign x
  have sy := sign y
  by_cases a : x.mantissa = 0
  · simp [lt,a]; omega
  by_cases b : y.mantissa = 0
  · simp [lt,b,a]; omega
  by_cases n : x.mantissa < 0
  · by_cases m : y.mantissa < 0
    · have nx := (neg_units n).1
      have ny := (neg_units m).1
      rcases Int.lt_trichotomy x.exponent y.exponent with e|e|e
      · have := mag_lt h k a b e
        simp [lt,a,b,n,m,e,Int.not_lt.mpr (Int.le_of_lt e)]; omega
      · simp [lt,a,b,n,m,e,same_exp e]
      · have := mag_lt k h b a e
        simp [lt,a,b,n,m,e]; omega
    · simp [lt,n,m]; omega
  · by_cases m : y.mantissa < 0
    · simp [lt,n,m]; omega
    have nx := (pos (x := x) (by omega)).1
    have ny := (pos (x := y) (by omega)).1
    rcases Int.lt_trichotomy x.exponent y.exponent with e|e|e
    · have := mag_lt h k a b e
      simp [lt,a,b,n,m,e,Int.not_lt.mpr (Int.le_of_lt e)]; omega
    · simp [lt,a,b,n,m,e,same_exp e]
    · have := mag_lt k h b a e
      simp [lt,a,b,n,m,e]; omega

theorem lt_trans (h : Normal x) (k : Normal y) (r : Normal z)
    (l : lt x y = true) (m : lt y z = true) : lt x z = true :=
  (lt_iff h r).mpr (Int.lt_trans ((lt_iff h k).mp l) ((lt_iff k r).mp m))

theorem canonical (h : Normal x) (k : Normal y) : units x = units y ↔ x = y := by
  refine ⟨fun eq => ?_,congrArg units⟩
  have sx := sign x
  have sy := sign y
  by_cases a : x.mantissa = 0
  · have b : y.mantissa = 0 := by omega
    rcases h with h|h
    · rcases k with k|k
      · exact h.trans k.symm
      · omega
    · omega
  have b : y.mantissa ≠ 0 := by omega
  have em : mag x = mag y := by
    by_cases n : x.mantissa < 0
    · have := (neg_units n).1; have := (neg_units (x := y) (by omega)).1; omega
    · have := (pos (x := x) (by omega)).1; have := (pos (x := y) (by omega)).1; omega
  have e : x.exponent = y.exponent := by
    rcases Int.lt_trichotomy x.exponent y.exponent with f|f|f
    · have := mag_lt h k a b f; omega
    · exact f
    · have := mag_lt k h b a f; omega
  have l := same_exp e
  have r := same_exp e.symm
  have m : x.mantissa = y.mantissa := by omega
  cases x; cases y; simp_all

end XRPL.IouAmountOrder
