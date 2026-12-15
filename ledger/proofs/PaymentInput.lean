import PaymentAdmission
import PaymentDelivery

namespace XRPL.PaymentInput
open ApplyPayment (Packet)
open PaymentAdmission (Admitted Checks)
open PaymentDisposition (Context)
open RouteFactory (Env)
open RouteSlots (Services)
open PathField (Paths)
open FlowInterfaceIntegral (normalized)

def withPaths (x : Packet) (p : Paths) : Packet := {x with paths := some p}

def evaluate (e : Env) (w : Services) (x : Packet) (a : Checks) (f : PaymentApply.Facts)
    (c : Context) (bs : List Nat) := do
  let (p,tail) ← PathField.parse bs
  return (PaymentAdmission.run e.rules (withPaths x p) a (PaymentFlow.factory e w f) c,tail)

variable {e : Env} {w : Services} {x : Packet} {a : Checks} {f : PaymentApply.Facts} {c : Context}
  {r : Activation.Rules} {bs tail : List Nat} {b : InvariantFallback.Candidate}

theorem delivered :
    evaluate e w x a f c bs = some (some (.applied b),tail) ∧ b.code = 0 ↔
    ∃ raw, PathSplit.ValidPaths raw ∧ bs = PathField.encode raw ++ tail ∧
      let y := withPaths x (PathField.normalize raw)
      let d := PaymentAdmission.context c a y
      Admitted e.rules y a ∧ PaymentApply.Accepted (PaymentFlow.apply e w y f) ∧
      PaymentDisposition.CanKeep d ∧ b = ⟨0,d.fee,some .full,d.config.tests⟩ := by
  constructor
  · rintro ⟨hit,zero⟩
    obtain ⟨⟨p,t⟩,read,h⟩ := Option.bind_eq_some.mp hit
    obtain ⟨raw,v,eq,rfl⟩ := PathProof.parse_iff.mp read
    let y := withPaths x (PathField.normalize raw)
    change some (PaymentAdmission.run e.rules y a (PaymentFlow.factory e w f) c,t) =
      some (some (.applied b),tail) at h
    obtain ⟨applied,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    unfold PaymentAdmission.run at applied
    split at applied
    next good =>
      obtain ⟨acc,keep,same⟩ := PaymentDisposition.payment (Option.some.inj applied) zero
      exact ⟨raw,v,eq,PaymentAdmission.admitted.mp good,acc,keep,same⟩
    contradiction
  rintro ⟨raw,v,rfl,k,yes,keep,eq⟩
  let y := withPaths x (PathField.normalize raw)
  have h : PaymentAdmission.Paid e.rules y a (PaymentFlow.factory e w f) c :=
    PaymentAdmission.paid.mpr ⟨k,yes,keep⟩
  obtain ⟨u,applied,zero⟩ := h
  have hit := applied
  unfold PaymentAdmission.run at hit
  split at hit
  next =>
    have same : u = b := (PaymentDisposition.payment (Option.some.inj hit) zero).2.2.trans eq.symm
    rw [← same]
    rw [evaluate,PathProof.encoded v]
    exact ⟨congrArg (fun out => some (out,tail)) applied,zero⟩
  contradiction

theorem local_check :
    ApplyPaymentFlight.canonical x = true ↔ PathProof.localOK (x.paths.getD []) = true := by
  simp only [ApplyPaymentFlight.paths,PathProof.nonzero,Ne,PathRoute.zero]

theorem canonical (h : Admitted r x a) (onRule : Activation.Active r AmendmentTable.fixCleanup3_5_0.id) :
    PathProof.localOK (x.paths.getD []) = true :=
  local_check.mp (ApplyPaymentPassed.bounded (ApplyPaymentPassed.passed.mpr h.2.1) onRule)

theorem positive (h : Admitted r x a) :
    0 < x.amount.mantissa ∧ (ApplyPayment.maxSource x).negative = false := by
  have t := ApplyPaymentPassed.positive (ApplyPaymentPassed.passed.mpr h.2.1)
  simp [OfferCreate.Amount.positive] at t
  exact ⟨Nat.pos_of_ne_zero t.1.2,t.2.1⟩

theorem costs (ready : PaymentFlow.Ready e x f)
    (v : normalized (PaymentFlow.wire x f) = true)
    (success : PaymentAdmission.Paid e.rules x a (PaymentFlow.factory e w f) c)
    (honest : ReachableMix.Honest (RouteSlots.source e w
      (RouteSlots.request e w f.paths.base (PaymentFlow.wire x f)))) :
    let result := PaymentFlow.result e w x f
    result.actualIn.mantissa ≤ (ApplyPayment.maxSource x).mantissa ∧
    0 < result.actualOut.mantissa ∧ result.actualOut.mantissa ≤ x.amount.mantissa ∧
    (result.actualOut.mantissa < x.amount.mantissa → ApplyPayment.partialAllowed x = true) := by
  obtain ⟨g,yes,_⟩ := PaymentAdmission.paid.mp success
  obtain ⟨pos,nonneg⟩ := positive g
  have k := PaymentFlow.debits (w:=w) ready v yes nonneg honest
  have p := PaymentDelivery.partial_fill v ((PaymentFlow.accepted (w:=w) ready).mp yes).1 pos
  exact ⟨k.1,p⟩

end XRPL.PaymentInput
