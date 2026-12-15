import PoolOfferBounds

/-! Quality::ceil{In,Out} on typed pairs, including the runtime-error
    fallback for unrepresentable XRP products. -/
namespace XRPL.PoolOfferCeil
open PoolOffer
open PoolOfferBounds (value Valid)
open PoolSwap (Amount Kind valid)
open IouAmount (lt Scale)
open Activation (Rules enabled)
open AmendmentTable (fixReducedOffersV2 fixCleanup3_5_0)

inductive Calculation
  | value (a : Amount)
  | failure
  | overflow
  deriving DecidableEq, Repr

structure Arithmetic where
  divide : Bool → Nat → Amount → Bool → Option Amount
  multiply : Nat → Amount → Bool → Calculation

def strict (r : Option Rules) := r.any fun a => enabled a fixReducedOffersV2.id
def recover (r : Option Rules) := r.all fun a => enabled a fixCleanup3_5_0.id

def clamp (old new : Amount) := if lt old new then old else new

def limited (k : Kind) (r : Option Rules) (prior : Amount) : Calculation → Option Amount
  | .value a => some (clamp prior a)
  | .failure => if k == .xrp && recover r then some prior else none
  | .overflow => none

def ceilIn (a : Arithmetic) : CeilIn := fun fixed q v cap up =>
  if lt cap v.pay then (a.divide fixed q cap (if fixed then up else true)).map
    fun received => ⟨cap,clamp v.get received⟩
  else some v

def ceilOut (a : Arithmetic) (k : Kind) (r : Option Rules) : CeilOut := fun q v cap up =>
  if lt cap v.get then (limited k r v.pay (a.multiply q cap up)).map
    fun paid => ⟨paid,cap⟩
  else some v

def input (s : Scale) (r : Option Rules) (o : Offer) (v : Pair) (cap : Amount)
    (up : Bool) (a : Arithmetic) :=
  limitIn s (strict r) o v cap up (ceilIn a)

def output (s : Scale) (r : Option Rules) (o : Offer) (v : Pair) (cap : Amount)
    (up : Bool) (a : Arithmetic) :=
  limitOut s o v cap up (ceilOut a o.ki r)

variable {s : Scale} {r : Option Rules} {a : Arithmetic} {o : Offer}
  {v u : Pair} {cap prior x y : Amount} {fixed up : Bool} {q : Nat} {k : Kind}

theorem rules_none : strict none = false ∧ recover none = true := ⟨rfl,rfl⟩
theorem rules (r : Rules) : strict (some r) = enabled r fixReducedOffersV2.id ∧
    recover (some r) = enabled r fixCleanup3_5_0.id := ⟨rfl,rfl⟩

theorem inherit (old : strict r = false) (multi : o.multi = true) :
    input s r o v cap up a = ceilIn a false o.quality v cap true := by
  simp [input,limitIn,multi,old]

theorem directed (fix : strict r = true) (multi : o.multi = true) :
    input s r o v cap up a = ceilIn a true o.quality v cap up := by
  simp [input,limitIn,multi,fix]

theorem no_change_in (notLess : lt cap v.pay = false) :
    ceilIn a fixed q v cap up = some v := by simp [ceilIn,notLess]

theorem no_change_out (notLess : lt cap v.get = false) :
    ceilOut a k r q v cap up = some v := by simp [ceilOut,notLess]

theorem cut_in (less : lt cap v.pay = true) :
    ceilIn a fixed q v cap up = some u ↔ ∃ y,
      a.divide fixed q cap (if fixed then up else true) = some y ∧
      ⟨cap,clamp v.get y⟩ = u := by simp [ceilIn,less,Option.map_eq_some]

theorem cut_out (less : lt cap v.get = true) :
    ceilOut a k r q v cap up = some u ↔ ∃ x,
      limited k r v.pay (a.multiply q cap up) = some x ∧ ⟨x,cap⟩ = u := by
  simp [ceilOut,less,Option.map_eq_some]

theorem retry (less : lt cap v.get = true) (err : a.multiply q cap up = .failure) :
    ceilOut a k r q v cap up = some ⟨v.pay,cap⟩ ↔ k = .xrp ∧ recover r = true := by
  simp [ceilOut,less,err,limited]

theorem fatal (less : lt cap v.get = true) (err : a.multiply q cap up = .overflow) :
    ceilOut a k r q v cap up = none := by simp [ceilOut,less,err,limited]

theorem clipped (p : valid k x) (n : valid k y) :
    valid k (clamp x y) ∧ value k (clamp x y) = min (value k x) (value k y) := by
  simp only [clamp,PoolOfferBounds.order p n]
  split <;> simp_all <;> omega

theorem input_bound (multi : o.multi = true) (vok : Valid o v) (cp : valid o.ki cap)
    (div : ∀ fixed up y, a.divide fixed o.quality cap up = some y → valid o.ko y)
    (ok : input s r o v cap up a = some u) :
    Valid o u ∧ value o.ki u.pay = min (value o.ki v.pay) (value o.ki cap) ∧
      value o.ko u.get ≤ value o.ko v.get := by
  simp only [input,limitIn,multi,↓reduceIte] at ok
  cases less : lt cap v.pay
  · rw [no_change_in less] at ok
    cases ok
    exact ⟨vok,(Int.min_eq_left ((PoolOfferBounds.ge cp vok.1).mp less)).symm,Int.le_refl _⟩
  obtain ⟨w,yes,rfl⟩ := (cut_in less).mp ok
  obtain ⟨pos,eq⟩ := clipped vok.2 (div _ _ _ yes)
  exact ⟨⟨cp,pos⟩,(Int.min_eq_right (Int.le_of_lt ((PoolOfferBounds.order cp vok.1).mp less))).symm,
    by dsimp only; omega⟩

theorem output_bound (multi : o.multi = true) (vok : Valid o v) (cp : valid o.ko cap)
    (mul : ∀ y, a.multiply o.quality cap up = .value y → valid o.ki y)
    (ok : output s r o v cap up a = some u) :
    Valid o u ∧ value o.ko u.get = min (value o.ko v.get) (value o.ko cap) ∧
      value o.ki u.pay ≤ value o.ki v.pay := by
  simp only [output,limitOut,multi,↓reduceIte] at ok
  cases less : lt cap v.get
  · rw [no_change_out less] at ok
    cases ok
    exact ⟨vok,(Int.min_eq_left ((PoolOfferBounds.ge cp vok.2).mp less)).symm,Int.le_refl _⟩
  obtain ⟨w,yes,rfl⟩ := (cut_out less).mp ok
  have bound : valid o.ki w ∧ value o.ki w ≤ value o.ki v.pay := by
    cases err : a.multiply o.quality cap up with
    | overflow => simp [err,limited] at yes
    | failure =>
      simp [err,limited] at yes
      rw [← yes.2]
      exact ⟨vok.1,Int.le_refl _⟩
    | value y =>
      rw [err,limited] at yes
      cases yes
      obtain ⟨pos,eq⟩ := clipped vok.1 (mul _ err)
      exact ⟨pos,by omega⟩
  exact ⟨⟨bound.1,cp⟩,(Int.min_eq_right (Int.le_of_lt ((PoolOfferBounds.order cp vok.2).mp less))).symm,
    bound.2⟩

end XRPL.PoolOfferCeil
