import PoolDecimalAdd
import PoolSwapReturn

namespace XRPL.PoolSwapDenominator
open PoolSwap PoolSwapTrace PoolSwapFee PoolSwapIntegral PoolSwapScale
open PoolSwapForward (den out ratio)
open PoolSwapExact (Safe weight scale)
open IouAmount (Scale)

variable {s : Scale} {ki ko : Kind} {a b x y z t u : Nat}

theorem discounted (p : 0 < x) (h : t ≤ 1000) (lim : x*weight t < 10^digits s) :
    net s x t = norm s (x*weight t) (-5) := by
  rw [net,weight_cast s h]
  exact cast_product p (by unfold weight scale; omega) lim 0 (-5) .down

theorem sum (p : 0 < a) (r : a < 10^digits s) (i : 0 < x)
    (h : t ≤ 1000) (lim : x*weight t < 10^digits s) :
    units (den s a x t) ≤ units (PoolSwap.cast ⟨s,.down⟩ (integral a)) + units (net s x t) := by
  change units (plus ⟨s,.down⟩ (PoolSwap.cast ⟨s,.down⟩ (integral a)) (net s x t)) ≤ _
  rw [show integral a = embed a 0 by rfl,from_cast p r,discounted i h lim]
  have l := high s
  exact PoolDecimalAdd.plus_bound s (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
    (by simp only [norm,lift,embed]; omega) (by simp only [norm,lift,embed]; omega)

def Remaining (s : Scale) (a b x t : Nat) :=
  let d := den s a x t
  let r := ratio s a b x t
  let z := out s a b x t
  0 < d.mantissa → 0 ≤ z.mantissa →
    units (numerator s (integral a) (integral b))*grid ≤ units r * units d ∧
    units z + units r ≤ units (PoolSwap.cast ⟨s,.down⟩ (integral b)) ∧
    -256 ≤ z.exponent

theorem rounds (p : 0 < a) (q : 0 < b) (i : 0 < x) (h : t ≤ 1000)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (remaining : Remaining s a b x t) : PoolSwapForward.Rounded s a b x t := by
  intro hd hz
  have ra := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a q) r
  exact ⟨sum p ra i h lim,remaining hd hz⟩

theorem safe (p : 0 < a) (q : 0 < b) (i : 0 < x) (h : t ≤ 1000)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s) (k : ko ≠ .iou)
    (remaining : Remaining s a b x t) (hit : inUnits s ki ko a b x t = some y) :
    Safe a b x y t :=
  PoolSwapForward.safe p q i h r lim k (rounds p q i h r lim remaining) hit

theorem roundtrip (p : 0 < a) (q : 0 < b) (i : 0 < x) (m : 0 < y)
    (h : t ≤ 1000) (j : u ≤ 1000) (k : ki ≠ .iou) (l : ko ≠ .iou)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (r' : (b-y)*(a+x) < 10^digits s) (lim' : y*weight u < 10^digits s)
    (rf : Remaining s a b x t)
    (rg : Remaining s (b-y) (a+x) y u)
    (left : inUnits s ki ko a b x t = some y)
    (right : inUnits s ko ki (b-y) (a+x) y u = some z) :
    z ≤ x ∧ (0 < t ∨ 0 < u → z < x) := by
  have keep := PoolSwapExact.retained p q (safe p q i h r lim l rf left)
  exact PoolSwapReturn.roundtrip p q i m h j k l r lim r' lim'
    (rounds p q i h r lim rf) (rounds (by omega) (by omega) m j r' lim' rg) left right

end XRPL.PoolSwapDenominator
