import PaymentInput

namespace XRPL.PaymentToken
open ApplyPayment (Packet maxSource)
open PaymentAdmission (Admitted Checks)
open RouteFactory (Env)
open RouteSlots (Services)
open PaymentFlow
open FlowInterfaceIntegral (normalized whole)
open AmendmentTable (fixCleanup3_2_0)

variable {e : Env} {w : Services} {x : Packet} {a : Checks} {f : PaymentApply.Facts}
  {m : OfferCreate.Amount}

theorem checked (h : Admitted e.rules x a) :
    ApplyPaymentDispatch.run e.rules a.request a.validity x a.ids = 0 :=
  ApplyPaymentDispatch.run_iff.mpr ⟨h.1,ApplyPaymentPassed.passed.mpr h.2.1,h.2.2.1⟩

theorem field (h : Admitted e.rules x a) (onRule : Activation.Active e.rules fixCleanup3_2_0.id)
    (present : m = x.amount ∨ x.sendMax = some m ∨ x.deliverMin = some m)
    (t : m.asset.token = true) : whole m = true ∧ PaymentMinimum.Whole m := by
  obtain ⟨sign,exp,bound⟩ := ApplyPaymentDispatch.tokens (checked h) onRule m present t
  simp [whole,PaymentMinimum.Whole,t,sign,exp,bound]

theorem maximum (h : Admitted e.rules x a) (onRule : Activation.Active e.rules fixCleanup3_2_0.id)
    (t : (maxSource x).asset.token = true) : whole (maxSource x) = true := by
  apply (field (m:=maxSource x) h onRule _ t).1
  cases u : x.sendMax with
  | some y => exact .inr (.inl (by rw [ApplyPayment.explicit u]))
  | none =>
    left
    cases s : x.amount.asset with
    | mpt => simp [maxSource,u,s]
    | issue c i =>
      by_cases h : c = 0 <;> simp [maxSource,u,s,h,OfferCreate.Asset.token] at t

theorem valid (h : Admitted e.rules x a) (onRule : Activation.Active e.rules fixCleanup3_2_0.id)
    (t : x.amount.asset.token = true) (u : (maxSource x).asset.token = true) :
    normalized (wire x f) = true := by
  obtain ⟨w,_,s⟩ := field (m:=x.amount) h onRule (.inl rfl) t
  have p : (wire x f).sendMax = some (maxSource x) :=
    RippleTerms.positive (x:=PaymentApply.call x f.paths.isOpen) (PaymentInput.positive h).2
  rw [normalized,p]
  change (whole x.amount && !x.amount.negative && (some (maxSource x)).all whole) = true
  simp [s,w,maximum h onRule u]

theorem minimum (h : Admitted e.rules x a) (onRule : Activation.Active e.rules fixCleanup3_2_0.id)
    (t : x.amount.asset.token = true) (yes : x.deliverMin = some m) :
    x.amount.asset = m.asset ∧ PaymentMinimum.Whole m ∧ m.mantissa ≤ x.amount.mantissa := by
  obtain ⟨_,_,_,s,lo⟩ :=
    ApplyPaymentPassed.minimum_ok (ApplyPaymentPassed.passed.mpr h.2.1) yes
  have eq : x.amount.asset = m.asset := by
    simpa [OfferCreate.Asset.same,ApplyPaymentRoute.nonnative t,eq_comm] using s
  have u : m.asset.token = true := eq ▸ t
  have v := (field h onRule (.inr (.inr yes)) u).2
  have b := (field (m:=x.amount) h onRule (.inl rfl) t).2
  have j : RippleCalculate.same x.amount.asset m.asset = true := by rw [eq,RippleTerms.identity]
  rw [PaymentMinimum.integral j b v] at lo
  exact ⟨eq,v,by simpa using lo⟩

theorem acceptance (h : Admitted e.rules x a)
    (onRule : Activation.Active e.rules fixCleanup3_2_0.id)
    (t : x.amount.asset.token = true) (u : (maxSource x).asset.token = true)
    (ready : Ready e x f) :
    PaymentApply.Accepted (apply e w x f) ↔ (result e w x f).code = 0 ∧
      ∀ m, x.deliverMin = some m → m.mantissa ≤ (result e w x f).actualOut.mantissa := by
  cases yes : x.deliverMin with
  | none => simp [PaymentDelivery.no_min ready yes]
  | some m =>
    obtain ⟨eq,v,le⟩ := minimum h onRule t yes
    have cmp : RippleCalculate.same x.amount.asset m.asset = true := by rw [eq,RippleTerms.identity]
    rw [PaymentDelivery.enough ready (valid h onRule t u) yes cmp v le]
    simp

end XRPL.PaymentToken
