import PoolDecimalSize

namespace XRPL.PoolSwapDivision
open PoolSwap PoolSwapTrace PoolSwapFee PoolSwapScale
open PoolSwapForward (den out ratio)
open PoolSwapExact (Safe weight scale)
open PoolDecimalUp (Modern)
open IouAmount (Scale)

variable {s : Scale} {ki ko : Kind} {a b x y z t u : Nat}

set_option exponentiation.threshold 512 in
theorem exponent (p : 0 < a) (r : a < 10^digits s) (i : 0 < x)
    (h : t ≤ 1000) (lim : x*weight t < 10^digits s)
    (pos : 0 < (den s a x t).mantissa) : (den s a x t).exponent ≤ 197 := by
  have sum := PoolSwapDenominator.sum p r i h lim
  have bound := PoolSwapForward.denom_bound p r i h lim sum
  have le : units (den s a x t) ≤ (a+x)*grid := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < scale by decide)
    apply Nat.le_trans bound
    rw [Nat.add_mul a x,Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
  have size := Nat.pow_le_pow_right (n := 10) (by decide) (high s)
  have rx := Nat.le_mul_of_pos_right x (show 0 < weight t by unfold weight scale; omega)
  have small : a+x < 10^198 := by omega
  apply Int.le_of_not_gt
  intro big
  have low := Nat.pow_le_pow_right (n := 10) (by decide)
    (show 198+256 ≤ ((den s a x t).exponent+256).toNat by omega)
  rw [Nat.pow_add _ 198] at low
  have ge : 10^198*grid ≤ units (den s a x t) :=
    Nat.le_trans low (Nat.le_mul_of_pos_left _ (by omega))
  exact Nat.not_le_of_lt small (Nat.le_of_mul_le_mul_right (Nat.le_trans ge le) positive)

theorem divide (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (pos : 0 < (den s a x t).mantissa) :
    units (numerator s (integral a) (integral b))*grid ≤
      units (ratio s a b x t)*units (den s a x t) := by
  have ra := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a q) r
  have e := exponent p ra i h lim pos
  have num : numerator s (integral a) (integral b) = norm s (a*b) 0 :=
    cast_product p q r 0 0 .up
  have sz := PoolDecimalSize.norm m (Nat.mul_pos p q) r 0
  have sd : (den s a x t).mantissa.natAbs ≤ 10^22 := by
    change (plus ⟨s,.down⟩ (PoolSwap.cast ⟨s,.down⟩ (integral a))
      (PoolSwapIntegral.net s x t)).mantissa.natAbs ≤ 10^22
    rw [show integral a = embed a 0 by rfl,from_cast p ra,PoolSwapDenominator.discounted i h lim]
    have w : 0 < weight t := by unfold weight scale; omega
    exact PoolDecimalSize.sum s (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
      (PoolDecimalSize.norm m p ra 0).2.1 (PoolDecimalSize.norm m (Nat.mul_pos i w) lim (-5)).2.1
  rw [ratio,num]
  exact PoolDecimalDivide.bounded m sz.1 (Int.ofNat_nonneg _) sz.2.2 pos sd e

def Subtraction (s : Scale) (a b x t : Nat) :=
  0 < (den s a x t).mantissa → 0 ≤ (out s a b x t).mantissa →
    units (out s a b x t) + units (ratio s a b x t) ≤
      units (PoolSwap.cast ⟨s,.down⟩ (integral b)) ∧ -256 ≤ (out s a b x t).exponent

theorem remaining (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (sub : Subtraction s a b x t) : PoolSwapDenominator.Remaining s a b x t := by
  intro hd hz
  exact ⟨divide m p q i h r lim hd,sub hd hz⟩

theorem safe (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (k : ko ≠ .iou) (sub : Subtraction s a b x t) (hit : inUnits s ki ko a b x t = some y) :
    Safe a b x y t :=
  PoolSwapDenominator.safe p q i h r lim k (remaining m p q i h r lim sub) hit

theorem roundtrip (modern : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x) (m : 0 < y)
    (h : t ≤ 1000) (j : u ≤ 1000) (k : ki ≠ .iou) (l : ko ≠ .iou)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (r' : (b-y)*(a+x) < 10^digits s) (lim' : y*weight u < 10^digits s)
    (rf : Subtraction s a b x t)
    (rg : Subtraction s (b-y) (a+x) y u)
    (left : inUnits s ki ko a b x t = some y)
    (right : inUnits s ko ki (b-y) (a+x) y u = some z) :
    z ≤ x ∧ (0 < t ∨ 0 < u → z < x) := by
  have keep := PoolSwapExact.retained p q (safe modern p q i h r lim l rf left)
  exact PoolSwapDenominator.roundtrip p q i m h j k l r lim r' lim'
    (remaining modern p q i h r lim rf)
    (remaining modern (by omega) (by omega) m j r' lim' rg) left right

end XRPL.PoolSwapDivision
