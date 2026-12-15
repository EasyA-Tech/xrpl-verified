import PoolDecimalMinus

namespace XRPL.PoolSwapCertified
open PoolSwap PoolSwapTrace PoolSwapFee PoolSwapIntegral PoolSwapScale
open PoolSwapForward (den out ratio)
open PoolSwapExact (Safe weight Product)
open PoolDecimalUp (Modern)
open IouAmount (Scale)

variable {s : Scale} {ki ko : Kind} {a b x y z t u : Nat}

theorem minus_bound (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (pos : 0 < (den s a x t).mantissa) (hz : 0 < (out s a b x t).mantissa) :
    units (out s a b x t) + units (ratio s a b x t) ≤
      units (PoolSwap.cast ⟨s,.down⟩ (integral b)) ∧ -256 ≤ (out s a b x t).exponent := by
  have rb := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left b p) r
  have w := PoolDecimalSize.norm m q rb 0
  have eq : PoolSwap.cast ⟨s,.down⟩ (integral b) = norm s b 0 := from_cast q rb 0 .down
  have j := PoolDecimalGap.relation m p q i h r lim pos
  rw [amount q rb] at j
  have qp : 0 < (ratio s a b x t).mantissa := by
    have gt := Nat.mul_pos q positive
    apply Int.lt_of_not_ge
    intro neg
    rw [units,Int.toNat_of_nonpos neg,Nat.zero_mul,Nat.zero_mul] at j
    exact Nat.not_le_of_gt gt j
  apply PoolDecimalMinus.positive _ qp (PoolDecimalMagnitude.ratio s a b x t) _
    (PoolDecimalGap.distance m p q i h r lim pos) hz
  · rw [eq]; exact w.1
  · rw [eq]; exact w.2.2

theorem active (k : ko ≠ .iou) (pos : 0 < y)
    (hit : inUnits s ki ko a b x t = some y) :
    0 < (den s a x t).mantissa ∧ 0 < (out s a b x t).mantissa := by
  change (if (den s a x t).mantissa ≤ 0 then some (zero ko)
    else if (out s a b x t).mantissa < 0 then some (zero ko)
    else typed ⟨s,.down⟩ ko (out s a b x t) .down).map
      (fun z => z.mantissa.toNat) = some y at hit
  split at hit
  · simp [zero,k,integral] at hit; omega
  split at hit
  · simp [zero,k,integral] at hit; omega
  by_cases z : (out s a b x t).mantissa = 0
  · simp [typed,k,z,integral] at hit; omega
  · constructor <;> omega

theorem safe (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (k : ko ≠ .iou) (hit : inUnits s ki ko a b x t = some y) :
    Safe a b x y t := by
  by_cases z : y = 0
  · rw [z]; exact PoolSwapBounds.zero _ _ _ _
  have ⟨pos,hz⟩ := active k (by omega) hit
  exact PoolSwapDivision.safe m p q i h r lim k
    (fun _ _ => minus_bound m p q i h r lim pos hz) hit

theorem invariant (m : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (h : t ≤ 1000) (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (k : ko ≠ .iou) (hit : inUnits s ki ko a b x t = some y) :
    y < b ∧ y ≤ PoolSwapExact.output a b x t ∧
    a*b ≤ (a+x)*(b-y) ∧ (0 < t → a*b < (a+x)*(b-y)) := by
  have f := safe m p q i h r lim k hit
  have hi : t ≤ PoolSwapExact.scale := by unfold PoolSwapExact.scale; omega
  exact ⟨PoolSwapExact.retained p q f,(PoolSwapExact.forward p q).mpr f,
    PoolSwapExact.product hi f, fun pos => PoolSwapExact.strict p q i pos hi f⟩

theorem roundtrip (modern : Modern s) (p : 0 < a) (q : 0 < b) (i : 0 < x) (m : 0 < y)
    (h : t ≤ 1000) (j : u ≤ 1000) (k : ki ≠ .iou) (l : ko ≠ .iou)
    (r : a*b < 10^digits s) (lim : x*weight t < 10^digits s)
    (r' : (b-y)*(a+x) < 10^digits s) (lim' : y*weight u < 10^digits s)
    (left : inUnits s ki ko a b x t = some y)
    (right : inUnits s ko ki (b-y) (a+x) y u = some z) :
    z ≤ x ∧ (0 < t ∨ 0 < u → z < x) := by
  have f := safe modern p q i h r lim l left
  have keep := PoolSwapExact.retained p q f
  have g := safe modern (by omega) (by omega) m j r' lim' k right
  obtain ⟨bound,first,last⟩ := PoolSwapReturn.return_bound p q i h j f g
  exact ⟨bound,fun charge => charge.elim first (last m)⟩

end XRPL.PoolSwapCertified
