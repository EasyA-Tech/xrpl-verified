import ApplyPaymentClaim
import OfferDispatch

/-! Common checks with the typed Payment preflight and visible amounts. -/
namespace XRPL.ApplyPaymentDispatch
open ApplyPayment
open ApplyPaymentFlight (extra mask flight)
open GateDispatch (Calls Request context check)
open Activation (Rules Active)
open CommonFlight (Validity preflight1 preflightUniversal preflight2)
open CredentialPolicy (IDs)
open OfferDispatch (inspect)
open OfferCreate (Asset Amount)
open AmendmentTable (fixCleanup3_2_0)

def request (q : Request) (x : Packet) : Request :=
  let amounts := [some x.amount,x.sendMax,x.deliverMin].filterMap id
  {q with tx := {q.tx with
    kind := 0, src := x.account, flags := x.flags, fee := some x.fee,
    inspected := (amounts.map fun a => (1,inspect a)) ++ q.tx.inspected}}

def calls (r : Rules) (v : Validity) (x : Packet) (ids : IDs) : Calls :=
  {extra := extra r x ids,mask := mask r x,delegable := true,granular := true,
   validity := v,specific := flight r x ids,post := 0,threw := false}

def run (r : Rules) (q : Request) (v : Validity) (x : Packet) (ids : IDs) : Int :=
  check r (request q x) (calls r v x ids)

def common (r : Rules) (q : Request) (v : Validity) (x : Packet) (ids : IDs) :=
  context r (request q x) (calls r v x ids)

def Common (r : Rules) (q : Request) (v : Validity) (x : Packet) (ids : IDs) : Prop :=
  (q.proposal = true → q.dry = true) ∧
  preflight1 (common r q v x ids) (request q x).tx = 0 ∧
  preflightUniversal (common r q v x ids) (request q x).tx = 0 ∧
  preflight2 (common r q v x ids) (request q x).tx = 0

variable {x : Packet} {r : Rules} {q : Request} {v : Validity} {ids : IDs}

theorem settings (r : Rules) : DelegateRegistry.delegable r 1 = true ∧
    DelegateRegistry.hasGranular 0 = true ∧ Activation.change 0 = false :=
  ⟨(DelegateRegistry.whole_iff (k := 0) (by decide)).mpr
    ⟨by decide,Activation.payment_gate r⟩,by decide⟩

theorem run_iff : run r q v x ids = 0 ↔
    extra r x ids = true ∧ flight r x ids = 0 ∧ Common r q v x ids := by
  rw [run,GateDispatch.check_iff,GateDispatch.generic,CommonFlight.invoke_iff]
  constructor
  · rintro ⟨proposal,_,sys | ⟨_,_,feature,_,_,one,universal,specific,two,_⟩⟩
    · exact (Bool.false_ne_true sys.1).elim
    · exact ⟨feature,specific,proposal,one,universal,two⟩
  · rintro ⟨feature,specific,proposal,one,universal,two⟩
    exact ⟨proposal,rfl,.inr ⟨rfl,Activation.payment_gate r,feature,rfl,
      feature,one,universal,specific,two,rfl⟩⟩

theorem flags (pass : run r q v x ids = 0) :
    x.flags &&& mask r x = 0 ∧ CommonFlight.inner x.flags = q.parent := by
  have h := (CommonFlight.preflight1_iff _ _).mp (run_iff.mp pass).2.2.2.1
  exact ⟨((CommonFlight.zero_iff _ _ _ _ _ _).mp h.2.1).2.2.2,h.2.2.2.2.2.2.2.1⟩

theorem checked (pass : run r q v x ids = 0) (active : Active r fixCleanup3_2_0.id)
    (a : Amount) (field : a = x.amount ∨ x.sendMax = some a ∨ x.deliverMin = some a) :
    CommonFlight.amountOK (inspect a) = true := by
  have h := (CommonFlight.universal_iff _ _).mp (run_iff.mp pass).2.2.2.2.1
  apply (h (Activation.enabled_iff.mpr active) (1,inspect a) ?_).2
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨a,List.mem_filterMap.mpr ⟨some a,?_,rfl⟩,rfl⟩
  rcases field with rfl | h | h <;> simp_all only [List.mem_cons,true_or,or_true]

theorem tokens (pass : run r q v x ids = 0) (active : Active r fixCleanup3_2_0.id)
    (a : Amount) (field : a = x.amount ∨ x.sendMax = some a ∨ x.deliverMin = some a)
    (mpt : a.asset.token = true) :
    a.negative = false ∧ a.exponent = 0 ∧ a.mantissa < 2^63 := by
  have h := (CommonFlight.amount_iff _).mp (checked pass active a field)
  cases e : a.asset <;> simp [inspect,e,Asset.native,Asset.token] at mpt h
  exact h

end XRPL.ApplyPaymentDispatch
