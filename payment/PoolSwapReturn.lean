import PoolSwapForward
import PoolSwapReverse

namespace XRPL.PoolSwapReturn
open PoolSwap PoolSwapFee
open PoolSwapExact (Safe Product product strict weight scale)
open IouAmount (Scale)

variable {s : Scale} {ki ko : Kind} {a b x y z t u : Nat}

/-- The second swap uses the first swap's updated reserves. -/
theorem return_bound (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (h : t ≤ 1000) (j : u ≤ 1000) (f : Safe a b x y t)
    (g : Safe (b-y) (a+x) y z u) :
    z ≤ x ∧ (0 < t → z < x) ∧ (0 < y → 0 < u → z < x) := by
  have ht : t ≤ scale := by unfold scale; omega
  have hu : u ≤ scale := by unfold scale; omega
  have keep := PoolSwapExact.retained p q f
  have first := product ht f
  have last := product hu g
  unfold Product at first last
  rw [Nat.sub_add_cancel (Nat.le_of_lt keep),Nat.mul_comm (b-y)] at last
  rw [Nat.mul_comm a b] at first
  have lo := Nat.le_of_mul_le_mul_left (Nat.le_trans first last) q
  refine ⟨by omega,?_,?_⟩
  · intro charged
    have up := strict p q i charged ht f
    rw [Nat.mul_comm a b] at up
    have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le up last)
    omega
  · intro moved charged
    have up := strict (by omega) (by omega) moved charged hu g
    rw [Nat.sub_add_cancel (Nat.le_of_lt keep),Nat.mul_comm (b-y)] at up
    have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt first up)
    omega

theorem roundtrip (p : 0 < a) (q : 0 < b) (i : 0 < x) (m : 0 < y)
    (h : t ≤ 1000) (j : u ≤ 1000) (k : ki ≠ .iou) (l : ko ≠ .iou)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (r' : (b-y)*(a+x) < 10^digits s) (lim' : y*weight u < 10^digits s)
    (rf : PoolSwapForward.Rounded s a b x t)
    (rg : PoolSwapForward.Rounded s (b-y) (a+x) y u)
    (left : inUnits s ki ko a b x t = some y)
    (right : inUnits s ko ki (b-y) (a+x) y u = some z) :
    z ≤ x ∧ (0 < t ∨ 0 < u → z < x) := by
  have f := PoolSwapForward.safe p q i h r lim l rf left
  have keep := PoolSwapExact.retained p q f
  have g := PoolSwapForward.safe (by omega) (by omega) m j r' lim' k rg right
  obtain ⟨bound,first,last⟩ := return_bound p q i h j f g
  exact ⟨bound,fun charge => charge.elim first (last m)⟩

theorem quoted (p : 0 < a) (q : 0 < b) (i : 0 < x) (m : 0 < y)
    (h : t ≤ 1000) (j : u ≤ 1000) (k : ki ≠ .iou) (l : ko ≠ .iou)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (r' : (b-y)*(a+x) < 10^digits s) (nz : 0 < z) (valid : z < a+x)
    (rf : PoolSwapForward.Rounded s a b x t)
    (rg : PoolSwapReverse.Rounded s (b-y) (a+x) z u)
    (left : inUnits s ki ko a b x t = some y)
    (right : outUnits s ko ki (b-y) (a+x) z u = some y) :
    z ≤ x ∧ (0 < t ∨ 0 < u → z < x) := by
  have f := PoolSwapForward.safe p q i h r lim l rf left
  have keep := PoolSwapExact.retained p q f
  have g := PoolSwapReverse.safe (by omega) nz valid j r' l k rg right
  obtain ⟨bound,first,last⟩ := return_bound p q i h j f g
  exact ⟨bound,fun charge => charge.elim first (last m)⟩

end XRPL.PoolSwapReturn
