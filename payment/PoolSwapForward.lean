import PoolSwapIntegral

namespace XRPL.PoolSwapForward
open PoolSwap PoolSwapTrace PoolSwapRound PoolSwapFee PoolSwapIntegral
open PoolSwapExact (Safe weight scale reserve)
open IouAmount (Scale)

variable {s : Scale} {ki ko : Kind} {a b x y t : Nat}

def den (s : Scale) (a x t : Nat) :=
  denominator s (integral a) (integral x) t

def ratio (s : Scale) (a b x t : Nat) :=
  divided ⟨s,.up⟩ (numerator s (integral a) (integral b)) (den s a x t)

def out (s : Scale) (a b x t : Nat) :=
  minus ⟨s,.down⟩ (PoolSwap.cast ⟨s,.down⟩ (integral b)) (ratio s a b x t)

/-- Conditions on the remaining three decimal operations. They are only
    needed when the code returns through the final typed conversion. -/
def Rounded (s : Scale) (a b x t : Nat) :=
  let d := den s a x t
  let r := ratio s a b x t
  let z := out s a b x t
  0 < d.mantissa → 0 ≤ z.mantissa →
    units d ≤ units (PoolSwap.cast ⟨s,.down⟩ (integral a)) + units (net s x t) ∧
    units (numerator s (integral a) (integral b))*grid ≤ units r * units d ∧
    units z + units r ≤ units (PoolSwap.cast ⟨s,.down⟩ (integral b)) ∧
    -256 ≤ z.exponent

theorem denom_bound (p : 0 < a) (r : a < 10^digits s) (i : 0 < x)
    (h : t ≤ 1000) (lim : x*weight t < 10^digits s)
    (sum : units (den s a x t) ≤ units (PoolSwap.cast ⟨s,.down⟩ (integral a)) + units (net s x t)) :
    units (den s a x t)*scale ≤ reserve (a*grid) (x*grid) t := by
  have d := Nat.mul_le_mul_right scale sum
  rw [amount p r,Nat.add_mul,net_units i h lim,Nat.mul_right_comm x] at d
  exact d

theorem safe (p : 0 < a) (q : 0 < b) (i : 0 < x) (h : t ≤ 1000)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s) (k : ko ≠ .iou)
    (rounding : Rounded s a b x t) (hit : inUnits s ki ko a b x t = some y) :
    Safe a b x y t := by
  have ra := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a q) r
  have rb := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left b p) r
  change (if (den s a x t).mantissa ≤ 0 then some (zero ko)
    else if (out s a b x t).mantissa < 0 then some (zero ko)
    else typed ⟨s,.down⟩ ko (out s a b x t) .down).map
      (fun z => z.mantissa.toNat) = some y at hit
  split at hit
  · have hy : y = 0 := by simpa [zero,k,integral] using hit.symm
    rw [hy]; exact PoolSwapBounds.zero _ _ _ _
  next hd =>
    split at hit
    · have hy : y = 0 := by simpa [zero,k,integral] using hit.symm
      rw [hy]; exact PoolSwapBounds.zero _ _ _ _
    next hz =>
      have nonneg := Int.le_of_not_gt hz
      obtain ⟨sum,div,sub,exp⟩ := rounding (Int.lt_of_not_ge hd) nonneg
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some.mp hit
      have conv := down k nonneg exp hu
      obtain ⟨n,rfl,_⟩ := PoolSwapConvert.typed_integer k hu
      rw [integral_units] at conv
      rw [amount q rb] at sub
      have np : b*grid*(a*grid) ≤ units (numerator s (integral a) (integral b))*grid := by
        rw [reserves p q r]
        exact Nat.le_of_eq (by ac_rfl)
      exact (PoolSwapBounds.rescaled positive positive).mp
        (PoolSwapBounds.forward np div (denom_bound p ra i h lim sum) sub (Nat.le_refl _) conv)

end XRPL.PoolSwapForward
