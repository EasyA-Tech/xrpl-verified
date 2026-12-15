import PoolSwapScale
import PoolSwapFactor

namespace XRPL.PoolSwapIntegral
open PoolSwap PoolSwapTrace PoolSwapRound PoolSwapFee PoolSwapScale
open PoolSwapExact (Safe weight scale)
open IouAmount (Scale Mode Config cap floorLog)
open LegacyMptNumber (external)

variable {s : Scale} {ki ko : Kind} {a b x y t : Nat} {v u : Amount} {c : Config}

theorem truncate (p : 0 ≤ v.mantissa) (e : -256 ≤ v.exponent) :
    units (exported v) ≤ units v := by
  have q : v.mantissa.toNat = v.mantissa.natAbs := by omega
  by_cases z : v.mantissa.natAbs > cap
  · simp only [exported,external,z,if_true,embed,units,q,
      show ∀ n : Nat, (n:Int).toNat = n by intro n; rfl,
      show (v.exponent+1+256).toNat = (v.exponent+256).toNat+1 by omega,
      Nat.pow_succ,Nat.mul_comm _ 10,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  · exact Nat.le_of_eq (value (.inl (by omega)) p e)

theorem down (k : ko ≠ .iou) (p : 0 ≤ v.mantissa) (e : -256 ≤ v.exponent)
    (hit : typed c ko v .down = some u) : units u ≤ units v := by
  obtain ⟨n,rfl,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ := PoolSwapConvert.typed_integer k hit
  · simp [integral_units]
  · rw [integral_units]
    have low : -256 ≤ (external v.mantissa.natAbs v.exponent).2 := by
      unfold external
      split <;> simp only <;> omega
    exact Nat.le_trans ((directions (v := (external v.mantissa.natAbs v.exponent).1)
      (m := .down) low (.inl rfl)).1 rfl).1 (truncate p e)

theorem normalized (p : 0 < a) (s : Scale) :
    units (norm s a 0) = a*grid := by
  simpa using norm_value p (r := 0) (by decide) s

theorem amount (p : 0 < a) (r : a < 10^digits s) (m : Mode) :
    units (cast ⟨s,m⟩ (integral a)) = a*grid := by
  change units (cast ⟨s,m⟩ (embed a 0)) = _
  rw [from_cast p r, normalized p]

theorem reserves (p : 0 < a) (q : 0 < b) (r : a*b < 10^digits s) :
    units (numerator s (integral a) (integral b)) = a*b*grid := by
  exact congrArg units (cast_product p q r 0 0 .up) |>.trans (normalized (Nat.mul_pos p q) s)

theorem weight_cast (s : Scale) (h : t ≤ 1000) :
    factor s t = cast ⟨s,.down⟩ (embed (weight t) (-5)) := by
  have l := low s
  by_cases z : t = 0
  · subst t
    rw [(PoolSwapFactor.factor_zero s).2,
        cast_pow (k := 5) (by decide) (by decide) (by omega)]
    rcases cases_digits s with j|j <;> rw [j] <;> decide
  have w : 10^4 ≤ weight t := by unfold weight scale; omega
  have q : weight t < 10^(4+1) := by unfold weight scale; omega
  rw [PoolSwapFactor.factor_eq (by omega) h,cast_pow w q (by omega),lift,
      show digits s - 4 = digits s - 5 + 1 by omega,Nat.pow_succ,←Nat.mul_assoc]
  congr 1
  omega

def net (s : Scale) (x t : Nat) :=
  times ⟨s,.down⟩ (cast ⟨s,.down⟩ (integral x)) (factor s t)

theorem net_units (p : 0 < x) (h : t ≤ 1000) (r : x*weight t < 10^digits s) :
    units (net s x t) * scale = x*weight t*grid := by
  have u : 0 < weight t := by unfold weight scale; omega
  rw [net,weight_cast s h]
  have eq := cast_product p u r 0 (-5) .down
  dsimp only at eq
  rw [show integral x = embed x 0 by rfl,eq]
  exact norm_value (Nat.mul_pos p u) (r := 5) (by decide) s

end XRPL.PoolSwapIntegral
