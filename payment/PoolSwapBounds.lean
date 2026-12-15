import PoolSwapExact

/-! Directed-rounding composition. The endpoints use denomination M,
the fee uses 100000. Internal comparison witnesses do not need to be
canonical decimal pairs. -/
namespace XRPL.PoolSwapBounds
open PoolSwapExact

variable {a b x y t n d h r w m u v l z : Nat}

theorem fee_factor (scaleM : 0 < m)
    (fee : h*scale ≤ m*weight t) (inward : u ≤ x)
    (mul : v*m ≤ u*h) : v*scale ≤ x*weight t := by
  apply Nat.le_of_mul_le_mul_right _ scaleM
  calc
    v*scale*m = v*m*scale := by ac_rfl
    _ ≤ u*h*scale := Nat.mul_le_mul_right _ mul
    _ = u*(h*scale) := Nat.mul_assoc .. 
    _ ≤ x*(m*weight t) := Nat.mul_le_mul inward fee
    _ = x*weight t*m := by ac_rfl

theorem denominator (scaleM : 0 < m) (fee : h*scale ≤ m*weight t)
    (ao : l ≤ a) (xo : u ≤ x) (mul : v*m ≤ u*h) (add : d ≤ l+v) :
    d*scale ≤ reserve a x t := by
  have e := fee_factor scaleM fee xo mul
  have g := Nat.mul_le_mul_right scale ao
  have f := Nat.mul_le_mul_right scale add
  rw [Nat.add_mul] at f
  unfold reserve
  omega

theorem numerator (ai : a ≤ u) (bi : b ≤ v) (prod : u*v ≤ n*m) : b*a ≤ n*m := by
  rw [Nat.mul_comm b]
  exact Nat.le_trans (Nat.mul_le_mul ai bi) prod

theorem forward (np : b*a ≤ n*m) (div : n*m ≤ r*d)
    (denom : d*scale ≤ reserve a x t) (diff : z+r ≤ u) (bc : u ≤ b) (last : y ≤ z) :
    Safe a b x y t := by
  have le : r ≤ b-y := by omega
  calc
    b*(a*scale) = b*a*scale := (Nat.mul_assoc ..).symm
    _ ≤ n*m*scale := Nat.mul_le_mul_right _ np
    _ ≤ r*d*scale := Nat.mul_le_mul_right _ div
    _ = r*(d*scale) := Nat.mul_assoc ..
    _ ≤ (b-y)*reserve a x t := Nat.mul_le_mul le denom

theorem zero (a b x t : Nat) : Safe a b x 0 t := by
  unfold Safe reserve
  rw [Nat.sub_zero]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem reverse (scaleM : 0 < m) (np : b*a ≤ n*m) (div : n*m ≤ r*d)
    (denom : d ≤ b-y) (diff : r ≤ z+u) (ac : u ≤ a) (fee : h*scale ≤ m*weight t)
    (last : z*m ≤ w*h) (outward : w ≤ x) :
    Safe a b x y t := by
  have v := fee_factor scaleM fee outward last
  have l : r*scale ≤ reserve a x t := by
    have k := Nat.mul_le_mul_right scale diff
    have j := Nat.mul_le_mul_right scale ac
    unfold reserve
    rw [Nat.add_mul] at k
    omega
  calc
    b*(a*scale) = b*a*scale := (Nat.mul_assoc ..).symm
    _ ≤ n*m*scale := Nat.mul_le_mul_right _ np
    _ ≤ r*d*scale := Nat.mul_le_mul_right _ div
    _ = d*(r*scale) := by ac_rfl
    _ ≤ (b-y)*reserve a x t := Nat.mul_le_mul denom l

theorem rescaled (mx : 0 < m) (my : 0 < n) :
    Safe (a*m) (b*n) (x*m) (y*n) t ↔ Safe a b x y t := by
  have e : reserve (a*m) (x*m) t = reserve a x t * m := by
    unfold reserve
    rw [Nat.add_mul]
    ac_rfl
  rw [Safe,Safe,e,←Nat.sub_mul,
    show b*n*(a*m*scale) = b*(a*scale)*(m*n) by ac_rfl,
    show (b-y)*n*(reserve a x t*m) = (b-y)*reserve a x t*(m*n) by ac_rfl]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.mul_pos mx my),Nat.mul_le_mul_right _⟩

end XRPL.PoolSwapBounds
