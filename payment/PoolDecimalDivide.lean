import PoolDecimalQuotient
import PoolSwapDenominator

namespace XRPL.PoolDecimalDivide
open PoolSwap PoolSwapTrace PoolDecimalUp PoolDecimalDown PoolDecimalQuotient
open PoolSwapFee (digits high)
open IouAmount (Scale)

variable {s : Scale} {e f : Int} {a b : Nat} {x y : Amount}

theorem scaled (p : 0 < b) (h : -215 ≤ e-f) (k : -256 ≤ e) :
    value a e * grid ≤ value (ceiling (a*10^17) b) (e-f-22) * value b f := by
  have eq : (e-f-22+256).toNat + (f+256).toNat + 22 ≥ (e+256).toNat + 256 := by omega
  have lo := covers (a*10^17) p
  rw [Nat.mul_assoc a,←Nat.pow_add] at lo
  unfold value grid
  rw [Nat.mul_assoc a,←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (n := 10) (by decide) eq))
  rw [Nat.pow_add _ _ 22,Nat.pow_add,
    Nat.mul_comm _ (10^22),←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (Nat.le_of_eq (by ac_rfl))

theorem divide (m : Modern s) (p : 0 ≤ x.mantissa) (q : 0 < y.mantissa)
    (k : -256 ≤ x.exponent)
    (h : -215 ≤ x.exponent-y.exponent)
    (r : 10^13 ≤ x.mantissa.natAbs*10^17/y.mantissa.natAbs) :
    units x * grid ≤ units (PoolSwap.divided ⟨s,.up⟩ x y)*units y := by
  change value x.mantissa.toNat x.exponent * grid ≤
    pair (LegacyMptNumber.divided ⟨s,.up⟩ (magnitude x) (magnitude y)) *
      value y.mantissa.toNat y.exponent
  rw [show x.mantissa.toNat = x.mantissa.natAbs by omega,
      show y.mantissa.toNat = y.mantissa.natAbs by omega]
  exact Nat.le_trans (scaled (by omega) h k) (Nat.mul_le_mul_right _ (quotient m r h))

theorem bounded (m : Modern s) (p : 10^18 ≤ x.mantissa.natAbs) (z : 0 ≤ x.mantissa)
    (l : -18 ≤ x.exponent) (q : 0 < y.mantissa) (h : y.mantissa.natAbs ≤ 10^22)
    (t : y.exponent ≤ 197) :
    units x * grid ≤ units (PoolSwap.divided ⟨s,.up⟩ x y)*units y := by
  apply divide m z q (by omega) (by omega)
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

end XRPL.PoolDecimalDivide
