import LegacyMptNumber

namespace XRPL.LegacyMptNumberLaw
open LegacyMpt LegacyMptQuote LegacyMptNumber
open MptEndpoint (one ceiling)
open IouAmountFit (floor_bounds floor_eq)
open IouAmountRound (nearest_error)

variable {a b n q : Nat} {c : Config} {m : IouAmount.Mode} {x : Request} {f : Facts}

theorem configured {r : Activation.Rules} (h : useGuards r = true)
    (off : Activation.enabled r AmendmentTable.featureMPTokensV2.id = false) (mode : IouAmount.Mode)
    (saved : Option Activation.Rules) : (config r mode saved).useNumber = false := by
  simp [config,h,off]

theorem fallback {r : Activation.Rules} (h : useGuards r = false) (mode : IouAmount.Mode) :
    config r mode none = ⟨⟨.small,mode⟩,true⟩ := by
  have p : large r = false := by simp [useGuards] at h; exact h.1.1
  simp [config,h,scale,p]

theorem nearest (m : Nat) (e : Int) :
    let n := m*10^e.toNat
    let d := 10^(-e).toNat
    let v := rounded .nearest m e
    (2*n ≤ 2*v*d + d ∧ 2*v*d ≤ 2*n+d) ∧ (2*(n%d) = d → v%2 = 0) :=
  nearest_error _ (Nat.pow_pos (by decide)) false

theorem rounded_bound (mode : IouAmount.Mode) (a : Nat) (e : Int) :
    let v := a*10^e.toNat / 10^(-e).toNat
    v ≤ rounded mode a e ∧ rounded mode a e ≤ v+1 := by
  simp only [rounded]
  cases IouAmount.increment _ _ _ _ <;> simp

theorem integral_bound {v : Nat × Int} (h : integral m v = some n) : n ≤ ceiling := by
  unfold integral at h
  dsimp at h
  split at h
  · contradiction
  · rename_i p
    cases h
    exact Nat.le_of_not_gt p

theorem integral_exact (a : Nat) (p : a ≤ ceiling) (m : IouAmount.Mode) :
    integral m (a,0) = some a := by
  have h : ¬ a > IouAmount.cap := Nat.not_lt.mpr p
  simp [integral,external,h,rounded,IouAmount.guard,Nat.mod_one,IouAmountFit.increment_exact]

theorem factor (lo : one ≤ q) (hi : q < 2^32) :
    IouAmount.fit 15 q (-9) false = ⟨q*10^6,-15,⟨0,false⟩⟩ := by
  have p : 0 < q := by unfold one at lo; omega
  have a : 10^15 ≤ q*10^6 := by unfold one at lo; omega
  have b : q*10^6 < 10^16 := by omega
  have z := IouAmountScale.fit_scale p 15 6 (-9) false
  rw [← z]
  exact IouAmountFit.fit_exact a b _

theorem adjusted_bounds (p : 0 < a) (h : a ≤ ceiling) :
    adjusted a ≤ 15 ∧ 10^15 ≤ a*10^(adjusted a) ∧ a*10^(adjusted a) ≤ ceiling := by
  have ⟨l,u⟩ := floor_bounds p
  unfold adjusted
  by_cases q : IouAmount.floorLog a ≤ 15
  · have v := Nat.mul_le_mul_right (10^(15 - IouAmount.floorLog a)) l
    have w := Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (n := 15 - IouAmount.floorLog a) (a := 10) (by decide))
    rw [←Nat.pow_add,Nat.add_sub_of_le q] at v
    rw [←Nat.pow_add,show IouAmount.floorLog a + 1 + (15 - IouAmount.floorLog a) = 16 by omega] at w
    unfold ceiling; omega
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.pow_zero,Nat.mul_one]
  have := Nat.pow_le_pow_right (n := 10) (by decide) (show 15 ≤ IouAmount.floorLog a by omega)
  omega

theorem divide_width (p : 0 < a) (h : a ≤ ceiling) (lo : one ≤ q) (hi : q < 2^32) :
    a*10^(adjusted a)*10^17 < 2^128 ∧ 10^15 ≤ q*10^6 ∧ q*10^6 < 2^64 ∧
      -17 ≤ -(adjusted a : Int)-2 ∧ -(adjusted a : Int)-2 ≤ -2 := by
  have b := adjusted_bounds p h
  unfold ceiling at b
  unfold one at lo
  omega

theorem integral_def {v : Nat × Int} (p : rounded m (external v.1 v.2).1 (external v.1 v.2).2 ≤ IouAmount.cap) :
    ∃ r, integral m v = some r := by
  unfold integral
  dsimp only
  rw [if_neg (Nat.not_lt.mpr p)]
  exact ⟨_,rfl⟩

theorem scaled_bound (v : Nat) (bound : v < 2^64) (e : Int) (he : e ≤ -2)
    (mode : IouAmount.Mode) : ∃ r, integral mode (v,e) = some r := by
  let p := external v e
  have u : p.1 ≤ IouAmount.cap ∧ p.2 ≤ -1 := by
    unfold p external
    split <;> unfold IouAmount.cap at * <;> dsimp only <;> omega
  have b := rounded_bound mode p.1 p.2
  have d := Nat.pow_le_pow_right (n := 10) (by decide) (show 1 ≤ (-p.2).toNat by omega)
  have t := Nat.div_le_div_left d (a := p.1) (by decide)
  have lim : rounded mode p.1 p.2 ≤ IouAmount.cap := by
    rw [show p.2.toNat = 0 by omega,Nat.pow_zero,Nat.mul_one] at b
    unfold IouAmount.cap at *
    omega
  apply integral_def
  exact lim

theorem quotient_present (h : quotient a q < 2^64) (mode : IouAmount.Mode) :
    ∃ r, legacyQuotient mode a q = some r := by
  unfold legacyQuotient
  dsimp only
  rw [if_neg (Nat.not_le.mpr h)]
  exact scaled_bound _ (Nat.mod_lt _ (by decide)) _ (by omega) mode

theorem quotient_overflow : legacyQuotient m a q = none ↔ 2^64 ≤ quotient a q := by
  by_cases h : quotient a q < 2^64
  · obtain ⟨r,w⟩ := quotient_present h m
    simp [w,Nat.not_le.mpr h]
  · simp [legacyQuotient,Nat.le_of_not_gt h]

theorem checked_multiply (a0 : a ≤ ceiling) (r : multiply c a q = some n) : n ≤ ceiling := by
  unfold multiply at r
  split at r
  · cases r; exact a0
  · exact integral_bound r

theorem checked_divide (a0 : a ≤ ceiling) (r : divide c a q = some n) : n ≤ ceiling := by
  unfold divide at r
  split at r
  · cases r; exact a0
  split at r
  · contradiction
  split at r
  · cases r; decide
  split at r
  · exact integral_bound r
  · unfold legacyQuotient at r
    dsimp at r
    split at r
    · contradiction
    · exact integral_bound r

theorem legacy_overflow (profile : c.useNumber = false) (p : a ≠ 0) (lo : one < q) :
    divide c a q = none ↔ 2^64 ≤ quotient a q := by
  have u : q ≠ 0 := by unfold one at lo; omega
  simp [divide,Nat.ne_of_gt lo,p,u,profile,quotient_overflow]

theorem correction (a d : Nat) :
    let t := (a % d)*10^5
    d * ((a/d)*10^5 + t/d) + t%d = a*10^5 := by
  dsimp only
  rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod,←Nat.mul_assoc,←Nat.add_mul,Nat.div_add_mod]

theorem product_width (p : a < 10^19) (h : b < 10^19) : a*b < 2^128 := by
  have := Nat.mul_le_mul (Nat.le_of_lt p) (Nat.le_of_lt h)
  omega

theorem parity (c : Config) (a : Nat) :
    multiply c a one = some a ∧ divide c a one = some a := by simp [multiply,divide]

theorem issuer_old (own : x.source = x.issuer ∨ x.destination = x.issuer) (c : Config) (f : Facts) :
    old x (provide c x f) =
      if x.want ≤ x.budget then .deliver x.want else
      if x.allowPartial then .deliver x.budget else .failed := by
  have q := (LegacyMptPolicy.endpoint own f).1
  simp only [old,provide,q,(parity c x.want).1,(parity c x.budget).2]
  cases x.allowPartial <;> by_cases a : x.want ≤ x.budget <;>
    simp [a,show x.budget < x.want ↔ ¬x.want ≤ x.budget by omega]

end XRPL.LegacyMptNumberLaw
