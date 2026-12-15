import LegacyMptBridge
import PaymentChoice

/-! Composition with the apply branch, including failure in preparation.
The sheet projection covers only token amounts and issuance outstanding. -/
namespace XRPL.LegacyMptPayment
open LegacyMptBridge LegacyMptBalance
open ApplyPayment (Packet prepare maxSource)
open PaymentApply (Facts request Accepted legacyAmount)
open Activation (Rules Active enabled_iff)
open MptEndpoint (ceiling)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0 fixMPTDeliveredAmount)

def Valid (x : OfferCreate.Amount) (a : OfferCreate.Asset) :=
  x.asset = a ∧ x.negative = false ∧ x.exponent = 0 ∧ 0 < x.mantissa ∧ x.mantissa ≤ ceiling

structure Bound (r : Rules) (x : Packet) (t : Context) : Prop where
  iv : x.amount.asset = .mpt t.seq x.amount.asset.issuer
  dst : Valid x.amount x.amount.asset
  src : Valid (maxSource x) x.amount.asset
  minimum : ∀ y, x.deliverMin = some y → Valid y x.amount.asset
  off : ¬ Active r featureMPTokensV2.id
  fixed : Active r fixCleanup3_5_0.id

def bind (r : Rules) (t : Context) (x : Packet) (f : Facts) : Facts :=
  {f with legacy := facts r t (request x)}

def state (r : Rules) (t : Context) (x : Packet) (f : Facts) :=
  if (prepare r x f.common).code = 0 then (actual r t (request x)).state else t.state

variable {r : Rules} {t : Context} {x : Packet} {f : Facts} {other n : Nat}

theorem route (a : Bound r x t) : ApplyPayment.route r x = .legacy :=
  ApplyPaymentRoute.legacy.mpr ⟨by rw [a.iv]; rfl,a.off⟩

theorem on (a : Bound r x t) : (LegacyMpt.ofRules r).cleanup = true := enabled_iff.mpr a.fixed

theorem legacy (a : Bound r x t) (f : Facts) :
    PaymentChoice.old r x (bind r t x f) = (actual r t (request x)).result :=
  (fixed (on a) (x := request x) a.dst.2.2.2.1 a.src.2.2.2.2 t).symm

theorem accepted (a : Bound r x t) :
    Accepted (PaymentApply.run r x (bind r t x f)) ↔
      (prepare r x f.common).code = 0 ∧ (actual r t (request x)).result.applied = true := by
  rw [PaymentChoice.exact,route a]
  simp only [legacy a]
  rfl

theorem rollback (a : Bound r x t) (failure : ¬ Accepted (PaymentApply.run r x (bind r t x f))) :
    state r t x f = t.state := by
  rw [accepted a] at failure
  unfold state
  split
  · rename_i k
    have p : (actual r t (request x)).result.applied = false :=
      Bool.eq_false_iff.mpr (fun q => failure ⟨k,q⟩)
    exact LegacyMptSend.discard p
  · rfl

theorem conserved (a : Bound r x t) (ok : Sound t.state other) (f : Facts) :
    Sound (state r t x f) other := by
  unfold state
  split
  · exact account (on a) a.dst.2.2.2.1 a.src.2.2.2.2 ok
  · exact ok

theorem paid (a : Bound r x t) (ok : Sound t.state other)
    (both : LegacyMpt.holders (request x) = true) (distinct : x.account ≠ x.destination)
    (success : Accepted (PaymentApply.run r x (bind r t x f))) :
    ∃ n, (actual r t (request x)).result.attempted = some n ∧ 0 < n ∧ n ≤ x.amount.mantissa ∧
      let z := state r t x f
      let pay := MptEndpoint.ceil n (facts r t (request x)).rate
      n ≤ pay ∧ pay ≤ (maxSource x).mantissa ∧ z.outstanding + (pay - n) = t.state.outstanding ∧
      z.source.getD 0 + pay = t.state.source.getD 0 ∧
      z.destination.getD 0 = t.state.destination.getD 0 + n := by
  have ⟨p,h⟩ := (accepted a).mp success
  have link := fixed (on a) (x := request x) a.dst.2.2.2.1 a.src.2.2.2.2 t
  rw [link] at h
  have s := (LegacyMptResult.code_iff.mp h).2
  rw [link]
  simp only [state,if_pos p]
  exact spent (on a) a.dst.2.2.2.1 a.src.2.2.2.2 ok both distinct s

theorem metadata (a : Bound r x t)
    (success : Accepted (PaymentApply.run r x (bind r t x f))) :
    (PaymentApply.run r x (bind r t x f)).delivered = some (legacyAmount x n) ↔
      Active r fixMPTDeliveredAmount.id ∧
      (actual r t (request x)).result.attempted = some n ∧ n ≠ x.amount.mantissa := by
  have ⟨p,h⟩ := (accepted a).mp success
  rw [PaymentChoice.legacy_run (f := bind r t x f) p (route a)]
  have hit : PaymentChoice.old r x (bind r t x f) =
      LegacyMpt.run (LegacyMpt.ofRules r) (request x) (facts r t (request x)) := rfl
  rw [←legacy a f] at h ⊢
  have e := LegacyMptResult.delivered_iff (g := LegacyMpt.ofRules r)
    (x := request x) (f := facts r t (request x)) (n := n)
  rw [←hit] at e
  have eq (q : Option Nat) : q.map (legacyAmount x) = some (legacyAmount x n) ↔ q = some n := by
    cases q <;> simp [legacyAmount]
  rw [eq,e]
  simp only [h,LegacyMpt.ofRules,enabled_iff,true_and,request]

end XRPL.LegacyMptPayment
