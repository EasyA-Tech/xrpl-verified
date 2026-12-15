import ApplyPaymentPassed
import PaymentDisposition
import ApplySteps

/-! A fixed snapshot through payment dispatch. The branch here reports
    whether execution reaches the payment handler. An earlier fee claim
    can invoke the outer transactor without calling the handler. -/
namespace XRPL.PaymentAdmission
open ApplyPayment (Packet)
open Activation (Rules)
open ApplySteps (Funded)
open PaymentDisposition (Context)

structure Checks where
  request : GateDispatch.Request
  validity : CommonFlight.Validity
  ids : CredentialPolicy.IDs
  first : ApplySteps.Details
  inputs : ApplyPaymentClaim.Inputs
  before : Nat
  now : Nat
  second : CommonStages.Base
  setup : Int

def test (a : Checks) : ApplyPaymentClaim.Inputs :=
  {a.inputs with parent := a.request.parent}

def flight (r : Rules) (x : Packet) (a : Checks) :=
  ApplyPaymentDispatch.run r a.request a.validity x a.ids

def detail (r : Rules) (x : Packet) (a : Checks) :=
  {a.first with specific := ApplyPaymentClaim.claim r x a.ids (test a)}

def claim (r : Rules) (x : Packet) (a : Checks) :=
  ApplySteps.claim (flight r x a) x.account (detail r x a)

def action (r : Rules) (x : Packet) (a : Checks) (retry : Bool) :=
  ApplySteps.next a.before a.now retry (claim r x a) a.second

def enters (r : Rules) (x : Packet) (a : Checks) (retry : Bool) :=
  match action r x a retry with
  | .stop _ => false
  | .invoke pre _ => pre == 0 && a.setup == 0

def Admitted (r : Rules) (x : Packet) (a : Checks) :=
  ApplyPaymentFlight.extra r x a.ids = true ∧ ApplyPaymentPassed.Passed r x a.ids ∧
  ApplyPaymentDispatch.Common r a.request a.validity x a.ids ∧
  a.first.threw = false ∧ Funded a.first ∧
  ApplyPaymentClaim.claim r x a.ids (test a) = 0 ∧ a.before = a.now ∧
  (∃ n, a.second = .calculated n) ∧ a.setup = 0

def context (c : Context) (a : Checks) (x : Packet) : Context :=
  {c with fee := x.fee,config := {c.config with dry := a.request.dry,openView := a.inputs.isOpen}}

def run (r : Rules) (x : Packet) (a : Checks) (f : PaymentApply.Facts) (c : Context) :=
  if enters r x a c.retry then some (PaymentDisposition.resolve (context c a x) (PaymentApply.run r x f))
  else none

def Paid (r : Rules) (x : Packet) (a : Checks) (f : PaymentApply.Facts) (c : Context) :=
  ∃ b, run r x a f c = some (.applied b) ∧ b.code = 0

variable {r : Rules} {x : Packet} {a : Checks} {retry : Bool} {c : Context} {f : PaymentApply.Facts}

theorem nonzero (yes : flight r x a = 0) : x.account ≠ 0 := by
  intro zero
  have impossible : (0 : Nat) ∈ [100,101,102] :=
    (GateDispatch.no_zero (r:=r) (q:=ApplyPaymentDispatch.request a.request x)
      (c:=ApplyPaymentDispatch.calls r a.validity x a.ids) yes).mp zero
  contradiction

theorem claim_ok :
    claim r x a = 0 ↔ flight r x a = 0 ∧ a.first.threw = false ∧
    Funded a.first ∧ ApplyPaymentClaim.claim r x a.ids (test a) = 0 := by
  rw [claim,ApplySteps.claim_iff]
  constructor
  · rintro ⟨h,u,k,g⟩
    exact ⟨h,u,k.resolve_left (nonzero h),g⟩
  rintro ⟨h,u,k,g⟩
  exact ⟨h,u,.inr k,g⟩

theorem entered :
    enters r x a retry = true ↔ claim r x a = 0 ∧ a.before = a.now ∧
      (∃ n, a.second = .calculated n) ∧ a.setup = 0 := by
  cases e : a.second <;> by_cases h : a.before = a.now <;>
    by_cases k : claim r x a = 0 <;>
    simp [enters,action,ApplySteps.next,h,e,k,CommonStages.likely] <;>
    by_cases p : claim r x a < 100 ∨ retry = true <;> simp [p,k]

theorem admitted : enters r x a retry = true ↔ Admitted r x a := by
  simp only [entered,claim_ok,flight,ApplyPaymentDispatch.run_iff,ApplyPaymentPassed.passed,
    Admitted,and_assoc]

theorem skip (tec : 100 ≤ claim r x a) : enters r x a retry = false := by
  rw [←Bool.not_eq_true,entered]
  intro h
  have := h.1
  omega

theorem paid : Paid r x a f c ↔ Admitted r x a ∧
    PaymentApply.Accepted (PaymentApply.run r x f) ∧ PaymentDisposition.CanKeep (context c a x) := by
  by_cases h : enters r x a c.retry = true
  · rw [←PaymentDisposition.iff_paid]
    simp [Paid,run,h,admitted.mp h,PaymentDisposition.Paid]
  simp [Paid,run,h,mt admitted.mpr h]

theorem final (ok : Paid r x a f c) :
    a.request.dry = false ∧ a.before = a.now ∧ x.account ≠ 0 ∧
    (PaymentApply.run r x f).threw = false ∧ (PaymentApply.run r x f).code = 0 := by
  obtain ⟨h,v,w⟩ := paid.mp ok
  have k := entered.mp ((admitted (retry:=c.retry)).mpr h)
  exact ⟨w.2.2.1,k.2.1,nonzero (claim_ok.mp k.1).1,v⟩

end XRPL.PaymentAdmission
