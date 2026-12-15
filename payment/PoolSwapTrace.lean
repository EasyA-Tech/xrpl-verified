import PoolSwapBounds

/-! Verification of individual decimal runs by inequalities on intermediate
quantities. External amounts use a 10^-256 grid. Internal values are
comparison witnesses at this grid, with negative values mapped to zero. -/
namespace XRPL.PoolSwapTrace
open PoolSwap
open PoolSwapExact (Safe reserve scale weight Product)
open IouAmount (Scale Config)

def grid := (10:Nat)^256

def units (a : Amount) : Nat := a.mantissa.toNat * 10^(a.exponent+256).toNat

def feeOK (s : Scale) (t : Nat) : Bool :=
  decide (units (factor s t)*scale ≤ grid*weight t)

def productOK (s : Scale) (a b : Amount) : Bool :=
  let u : Config := ⟨s,.up⟩
  let p := units (cast u a)
  let q := units (cast u b)
  decide (units a ≤ p ∧ units b ≤ q ∧ p*q ≤ units (numerator s a b)*grid)

def sumOK (s : Scale) (a x : Amount) (t : Nat) : Bool :=
  let d : Config := ⟨s,.down⟩
  let p := units (cast d a)
  let q := units (cast d x)
  let v := units (times d (cast d x) (factor s t))
  feeOK s t && decide (p ≤ units a ∧ q ≤ units x ∧ v*grid ≤ q*units (factor s t) ∧
    units (denominator s a x t) ≤ p+v)

def inward (s : Scale) (a b x y : Amount) (t : Nat) : Bool :=
  let d : Config := ⟨s,.down⟩
  let n := numerator s a b
  let k := denominator s a x t
  let r := divided ⟨s,.up⟩ n k
  let z := minus d (cast d b) r
  units y == 0 || (productOK s a b && sumOK s a x t &&
    decide (units n * grid ≤ units r * units k ∧ units z + units r ≤ units (cast d b) ∧
      units (cast d b) ≤ units b ∧ units y ≤ units z))

def outward (s : Scale) (ko : Kind) (a b x y : Amount) (t : Nat) : Bool :=
  let u : Config := ⟨s,.up⟩
  match difference s ko b y with
  | none => false
  | some v =>
    let n := numerator s a b
    let k := cast u v
    let r := divided u n k
    let z := minus u r (cast u a)
    let w := divided u z (factor s t)
    productOK s a b && feeOK s t &&
      decide (0 < v.mantissa ∧ units n * grid ≤ units r * units k ∧
        units k ≤ units b - units y ∧ units r ≤ units z + units (cast u a) ∧
        units (cast u a) ≤ units a ∧ units z * grid ≤ units w * units (factor s t) ∧
        units w ≤ units x)

def checkedIn (s : Scale) (ki ko : Kind) (a b x : Amount) (t : Nat) :=
  (swapIn s ki ko a b x t).filter fun y => inward s a b x y t

def checkedOut (s : Scale) (ki ko : Kind) (a b y : Amount) (t : Nat) :=
  (swapOut s ki ko a b y t).filter fun x => outward s ko a b x y t

variable {s : Scale} {ki ko : Kind} {a b x y : Amount} {t : Nat}

theorem positive : 0 < grid := Nat.pow_pos (by decide)

theorem integral_units (n : Nat) : units (integral n) = n*grid := rfl

theorem scaled (h : -256 ≤ a.exponent) (p : 0 ≤ a.mantissa) :
    (units a : Int) = a.mantissa * (10:Int)^(a.exponent+256).toNat ∧
      ((units a : Int) = 0 ↔ a.mantissa = 0) ∧
      (a.exponent + 256).toNat + (-a.exponent).toNat = 256 + a.exponent.toNat := by
  have n : 0 < (10:Nat)^(a.exponent+256).toNat := Nat.pow_pos (by decide)
  refine ⟨by simp [units,Int.natCast_pow,Int.toNat_of_nonneg p],?_,by omega⟩
  simp only [units,Int.ofNat_eq_zero,Nat.mul_eq_zero,Int.toNat_eq_zero]; omega

theorem product_bound (ok : productOK s a b = true) :
    units b * units a ≤ units (numerator s a b) * grid := by
  simp only [productOK,decide_eq_true_eq] at ok
  exact PoolSwapBounds.numerator ok.1 ok.2.1 ok.2.2

theorem sum_bound (ok : sumOK s a x t = true) :
    units (denominator s a x t) * scale ≤ reserve (units a) (units x) t := by
  simp only [sumOK,feeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact PoolSwapBounds.denominator positive ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2

theorem inward_safe (ok : inward s a b x y t = true) :
    Safe (units a) (units b) (units x) (units y) t := by
  simp only [inward,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with h|⟨⟨k,z⟩,v,w,l,r⟩
  · rw [h]; exact PoolSwapBounds.zero _ _ _ _
  · exact PoolSwapBounds.forward (product_bound k) v (sum_bound z) w l r

theorem outward_safe (ok : outward s ko a b x y t = true) :
    Safe (units a) (units b) (units x) (units y) t := by
  unfold outward at ok
  dsimp only at ok
  split at ok
  · contradiction
  · simp only [feeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨p,f⟩,_,v,q,e,m,j,k⟩ := ok
    exact PoolSwapBounds.reverse positive (product_bound p) v q e m f j k

theorem input_bound (hit : checkedIn s ki ko a b x t = some y) :
    swapIn s ki ko a b x t = some y ∧ Safe (units a) (units b) (units x) (units y) t := by
  have ⟨h,q⟩ := Option.filter_eq_some.mp hit
  exact ⟨h,inward_safe q⟩

theorem output_bound (hit : checkedOut s ki ko a b y t = some x) :
    swapOut s ki ko a b y t = some x ∧ Safe (units a) (units b) (units x) (units y) t := by
  have ⟨h,q⟩ := Option.filter_eq_some.mp hit
  exact ⟨h,outward_safe q⟩

end XRPL.PoolSwapTrace
