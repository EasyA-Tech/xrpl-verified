import ApplyPayment

/-! Input projections, the route partition and branch-specific flag semantics. -/
namespace XRPL.ApplyPaymentRoute
open ApplyPayment
open Activation (Rules Active enabled_iff)
open AmendmentTable (featureMPTokensV2 fixCleanup3_4_0)
open OfferCreate (Amount Asset)

variable {r : Rules} {x : Packet} {c a : Nat} {z : Amount}

theorem flags (x : Packet) :
    (partialAllowed x = true ↔ x.flags &&& 0x20000 ≠ 0) ∧
    (defaultAllowed x = true ↔ x.flags &&& 0x10000 = 0) ∧
    (limitQuality x = true ↔ x.flags &&& 0x40000 ≠ 0) ∧
    (sponsor x = true ↔ x.flags &&& 0x80000 ≠ 0) := by
  simp [partialAllowed,defaultAllowed,limitQuality,sponsor]

theorem explicit_iff (h : x.sendMax.isSome = true) :
    maxSource x = z ↔ x.sendMax = some z := by
  obtain ⟨m,eq⟩ := Option.isSome_iff_exists.mp h
  simp [explicit eq,eq]

theorem native_cap (none : x.sendMax = Option.none) (native : x.amount.asset.native = true) :
    maxSource x = x.amount := by
  cases h : x.amount.asset <;> simp_all [maxSource,Asset.native]

theorem token_cap (none : x.sendMax = Option.none) (token : x.amount.asset.token = true) :
    maxSource x = x.amount := by
  cases h : x.amount.asset <;> simp_all [maxSource,Asset.token]

theorem iou_cap (none : x.sendMax = Option.none) (iou : x.amount.asset = .issue c a)
    (issued : c ≠ 0) :
    maxSource x = {x.amount with asset := .issue c x.account} := by
  simp [maxSource,none,iou,issued]

theorem shape (h : x.sendMax = none) :
    (maxSource x).mantissa = x.amount.mantissa ∧
    (maxSource x).exponent = x.amount.exponent ∧
    (maxSource x).negative = x.amount.negative := by
  cases a : x.amount.asset <;> simp [maxSource,h,a]
  split <;> simp

theorem nonnative (h : x.amount.asset.token = true) :
    x.amount.asset.native = false := by
  cases a : x.amount.asset <;> simp_all [Asset.token,Asset.native]

theorem ripple :
    route r x = .ripple ↔
    (x.paths.isSome = true ∨ x.sendMax.isSome = true ∨ x.amount.asset.native = false) ∧
    (x.amount.asset.token = false ∨ Active r featureMPTokensV2.id) := by
  simp [route,CommonStages.ite_eq_iff,enabled_iff,or_assoc]
  cases x.amount.asset.token <;> simp

theorem legacy :
    route r x = .legacy ↔ x.amount.asset.token = true ∧ ¬ Active r featureMPTokensV2.id := by
  cases t : x.amount.asset.token
  · simp [route,t,CommonStages.ite_eq_iff]
  simp [route,t,nonnative t,CommonStages.ite_eq_iff,enabled_iff]

theorem native :
    route r x = .native ↔
    x.amount.asset.native = true ∧ x.paths = none ∧ x.sendMax = none := by
  cases t : x.amount.asset.token
  · simp [route,t,CommonStages.ite_eq_iff,and_comm,and_assoc,and_left_comm]
  simp [route,t,nonnative t,CommonStages.ite_eq_iff]

theorem cleanup :
    required r x = true ↔ x.domain.isSome = true ∧ Active r fixCleanup3_4_0.id := by
  simp [required,enabled_iff]

theorem iou (h : x.amount.asset = .issue c a) (issued : c ≠ 0) :
    route r x = .ripple := by simp [ripple,h,Asset.native,Asset.token,issued]

theorem direct_implicit (h : route r x = .native) : maxSource x = x.amount :=
  native_cap (native.mp h).2.2 (native.mp h).1

theorem routed_mpt (h : x.amount.asset.token = true) :
    route r x = .ripple ↔ Active r featureMPTokensV2.id := by
  simp [ripple,h,nonnative h]

theorem presence (h : x.amount.asset.native = true) (path : x.paths = some []) :
    route r x = .ripple := by
  have token : x.amount.asset.token = false := by
    cases t : x.amount.asset.token
    · rfl
    rw [nonnative t] at h
    contradiction
  simp [ripple,path,token]

end XRPL.ApplyPaymentRoute
