import ApplyPaymentDispatch

/-! Type-specific preflight success, with consequences for each route. -/
namespace XRPL.ApplyPaymentPassed
open ApplyPayment
open ApplyPaymentFlight
open Activation (Rules enabled Active)
open AmendmentTable
open CredentialPolicy (IDs)
open OfferCreate (Asset Amount)

variable {r : Rules} {x : Packet} {ids : IDs}

def Passed (r : Rules) (x : Packet) (ids : IDs) :=
  (x.amount.asset.token = true → Active r featureMPTokensV1.id) ∧ eligibility r x = 0 ∧
  (second r = false → x.amount.asset.token = true → x.paths = none) ∧
  (Active r fixCleanup3_2_0.id → x.domain ≠ some 0) ∧ compatible r x = true ∧
  x.amount.legal = true ∧ (maxSource x).legal = true ∧ x.destination ≠ 0 ∧
  (x.sendMax.isSome = true → (maxSource x).positive = true) ∧ x.amount.positive = true ∧
  bad r (maxSource x).asset = false ∧ bad r x.amount.asset = false ∧
  (x.account = x.destination → RippleCalculate.same (maxSource x).asset x.amount.asset = true →
    x.paths ≠ none) ∧
  (xrp x = true → x.sendMax = none) ∧ (plain r x = true → x.paths = none) ∧
  (xrp x = true → partialAllowed x = false) ∧ (plain r x = true → limitQuality x = false) ∧
  (plain r x = true → defaultAllowed x = true) ∧ x.deliverMin.all (suitable x) = true ∧
  (Active r fixCleanup3_5_0.id → x.paths.isSome = true → canonical x = true) ∧
  CredentialPolicy.fields (enabled r fixCleanup3_4_0.id) ids = 0

theorem passed : flight r x ids = 0 ↔ Passed r x ids := by
  simp only [flight,checks,CommonFlight.first_cons]
  simp [CommonStages.ite_eq_iff,Activation.enabled_iff,Passed,and_assoc,CommonFlight.first]

theorem minimum_ok (ok : flight r x ids = 0) {m : Amount} (present : x.deliverMin = some m) :
    partialAllowed x = true ∧ m.legal = true ∧ m.positive = true ∧
    m.asset.same x.amount.asset = true ∧ PaymentBranch.less x.amount m = some false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,amount,_⟩ := passed.mp ok
  simpa [present,suitable,and_assoc] using amount

theorem fields (ok : flight r x ids = 0) :
    CredentialPolicy.fields (enabled r fixCleanup3_4_0.id) ids = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := passed.mp ok
  exact last

theorem positive (ok : flight r x ids = 0) :
    x.amount.positive = true ∧ (maxSource x).positive = true := by
  obtain ⟨_,_,_,_,_,_,_,_,h,pos,_⟩ := passed.mp ok
  refine ⟨pos,?_⟩
  cases yes : x.sendMax with
  | some m => exact h (by simp [yes])
  | none =>
    obtain ⟨v,_,sign⟩ := ApplyPaymentRoute.shape yes
    simp only [Amount.positive,sign,v]
    exact pos

theorem native (ok : flight r x ids = 0) (direct : route r x = .native) :
    x.account ≠ x.destination ∧ x.destination ≠ 0 ∧ 0 < drops x ∧ drops x ≤ 10^17 ∧
    partialAllowed x = false ∧ limitQuality x = false ∧ defaultAllowed x = true ∧
    x.deliverMin = none := by
  obtain ⟨_,_,_,_,_,leg,_,dst,_,pos,_,_,self,_,_,part,lim,deflt,_⟩ := passed.mp ok
  obtain ⟨isXRP,np,_⟩ := ApplyPaymentRoute.native.mp direct
  have pay := ApplyPaymentRoute.direct_implicit direct
  have same : RippleCalculate.same (maxSource x).asset x.amount.asset = true := by
    rw [pay]
    cases x.amount.asset <;> simp [RippleCalculate.same]
  have xp : xrp x = true := by simp [xrp,pay,isXRP]
  have pl : plain r x = true := by simp [plain,xp]
  have no : x.deliverMin = none := by
    cases e : x.deliverMin with
    | none => rfl
    | some m =>
      have h := (minimum_ok ok e).1
      rw [part xp] at h
      contradiction
  simp [Amount.positive] at pos
  simp [Amount.legal,isXRP] at leg
  exact ⟨fun eq => self eq same np,dst,by simp [drops,pos.1]; omega,
    by simp [drops,pos.1];omega,part xp,lim pl,deflt pl,no⟩

theorem legacy (ok : flight r x ids = 0) (old : route r x = .legacy) :
    Active r featureMPTokensV1.id ∧ x.paths = none ∧
    x.amount.asset = (maxSource x).asset ∧ limitQuality x = false ∧
    defaultAllowed x = true ∧ x.account ≠ x.destination := by
  obtain ⟨tok,off⟩ := ApplyPaymentRoute.legacy.mp old
  have e : second r = false := by simp [second,Bool.eq_false_iff,Activation.enabled_iff,off]
  have normal : plain r x = true := by simp [plain,e,tok]
  obtain ⟨v1,_,_,_,compatible',_,_,_,_,_,_,_,self,_,paths,_,lim,deflt,_⟩ := passed.mp ok
  have same : x.amount.asset = (maxSource x).asset := by
    simpa [compatible,e,tok,Asset.same,ApplyPaymentRoute.nonnative tok] using compatible'
  have pair : RippleCalculate.same (maxSource x).asset x.amount.asset = true := by
    rw [← same]
    cases x.amount.asset <;> simp [RippleCalculate.same]
  exact ⟨v1 tok,paths normal,same,lim normal,deflt normal,
    fun eq => self eq pair (paths normal)⟩

theorem bounded (ok : flight r x ids = 0) (active : Active r fixCleanup3_5_0.id) :
    canonical x = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := passed.mp ok
  cases p : x.paths
  · simp [canonical,p]
  exact h active (by simp [p])

theorem ownership {f : ApplyPaymentClaim.Inputs} {items : List CredentialPolicy.Id}
    (ok : flight r x (some items) = 0)
    (allow : ApplyPaymentClaim.claim r x (some items) f = 0) :
    CredentialPolicy.Shape (enabled r fixCleanup3_4_0.id) items ∧
    ∀ i ∈ items, CredentialPolicy.Owned x.account f.credentials i :=
  ⟨CredentialPolicy.fields_iff.mp (fields ok),
   (CredentialPolicy.valid_iff (fields ok)).mp (ApplyPaymentClaim.claim_iff.mp allow).2.2.1⟩

end XRPL.ApplyPaymentPassed
