import PoolDecimalMagnitude

namespace XRPL.PoolDecimalGap
open PoolSwap PoolSwapTrace PoolSwapFee PoolSwapIntegral
open PoolSwapForward (den ratio)
open PoolSwapExact (weight scale)
open PoolDecimalUp (Modern)
open IouAmount (Scale)

variable {s : Scale} {x y : Amount} {a b v t : Nat}

theorem gap (l : -18 ≤ x.exponent) (p : 10^18 ≤ x.mantissa.toNat)
    (q : y.mantissa.natAbs < 10^19) (h : units x ≤ units y * 10^14) :
    (x.exponent-y.exponent).toNat ≤ 16 := by
  apply Nat.le_of_not_gt
  intro big
  have e : (y.exponent+256).toNat + 16 ≤ (x.exponent+256).toNat := by omega
  have d := Nat.pow_le_pow_right (n := 10) (by decide) e
  rw [Nat.pow_add,Nat.mul_comm] at d
  have u := Nat.mul_le_mul_left x.mantissa.toNat d
  rw [←Nat.mul_assoc] at u
  unfold units at h
  rw [Nat.mul_right_comm] at h
  have := Nat.le_of_mul_le_mul_right (Nat.le_trans u h)
    (show 0 < 10^(y.exponent+256).toNat by exact Nat.pow_pos (by decide))
  omega

theorem relation (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < v)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : v*weight t < 10^digits s)
    (pos : 0 < (den s a v t).mantissa) :
    units (PoolSwap.cast ⟨s,.down⟩ (integral b)) ≤ units (ratio s a b v t)*10^14 := by
  have ra := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a q) r
  have rb := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left b p) r
  have div := PoolSwapDivision.divide m p q i h r lim pos
  have bound := PoolSwapForward.denom_bound p ra i h lim (PoolSwapDenominator.sum p ra i h lim)
  have le : units (den s a v t) ≤ (a+v)*grid := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < scale by decide)
    apply Nat.le_trans bound
    rw [Nat.add_mul a v,Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
  have size := Nat.pow_le_pow_right (n := 10) (by decide) (high s)
  have small := Nat.le_trans (Nat.mul_le_mul_left v
    (show 99000 ≤ weight t by unfold weight scale; omega))
    (Nat.le_trans (Nat.le_of_lt lim) size)
  have vv : v+1 ≤ 10^14 := by omega
  have big : a+v ≤ 10^14*a := by
    have z := Nat.mul_le_mul_right a vv
    rw [Nat.add_mul,Nat.one_mul] at z
    have := Nat.le_mul_of_pos_right v p
    omega
  rw [amount q rb]
  rw [reserves p q r] at div
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos p positive)
  calc
    b*grid*(a*grid) = a*b*grid*grid := by ac_rfl
    _ ≤ _ := div
    _ ≤ units (ratio s a b v t)*(10^14*a*grid) :=
      Nat.mul_le_mul_left _ (Nat.le_trans le (Nat.mul_le_mul_right _ big))
    _ = _ := by ac_rfl

theorem distance (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < v)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : v*weight t < 10^digits s)
    (pos : 0 < (den s a v t).mantissa) :
    let x := PoolSwap.cast ⟨s,.down⟩ (integral b)
    let y := ratio s a b v t
    (x.exponent-y.exponent).toNat ≤ 16 := by
  have rb := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left b p) r
  have w := PoolDecimalSize.norm m q rb 0
  have eq : PoolSwap.cast ⟨s,.down⟩ (integral b) = PoolSwapScale.norm s b 0 :=
    PoolSwapScale.from_cast q rb 0 .down
  apply gap _ _ (PoolDecimalMagnitude.ratio s a b v t) (relation m p q i h r lim pos)
  · rw [eq]; exact w.2.2
  · rw [eq]
    exact w.1

end XRPL.PoolDecimalGap
