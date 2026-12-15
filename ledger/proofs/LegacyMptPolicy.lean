import LegacyMptResult
import MptEndpointGuard

/-! Route the fee, authorization, transfer and inherited lock queries to a
single MPT policy view. The deposit check is a separate observation. -/
namespace XRPL.LegacyMptPolicy
open LegacyMpt LegacyMptQuote
open MptEndpointGuard (View frozen globalLock vault)
open MptEndpointPolicy (legacy transfer Through transfer_iff)
open MptEndpoint (one ceiling)

def anyFrozen (r : Activation.Rules) (v : View) (seq : Nat) (x : Request) : Bool :=
  globalLock v seq x.issuer || v.locked x.source seq x.issuer ||
  v.locked x.destination seq x.issuer || vault r v x.source seq x.issuer 5 ||
  vault r v x.destination seq x.issuer 5

def project (r : Activation.Rules) (v : View) (seq : Nat) (x : Request) (f : Facts) : Facts :=
  let a := OfferCreate.Asset.mpt seq x.issuer
  {f with sourceAuth := legacy r v.auth x.source 5 a
          destinationAuth := legacy r v.auth x.destination 5 a
          transfer := transfer r v.rights x.source x.destination 5 a
          frozen := anyFrozen r v seq x
          rate := StepPolicyFees.base v.fees a}

variable {v : View} {r : Activation.Rules} {seq : Nat} {x : Request} {f : Facts}

theorem pair :
    anyFrozen r v seq x = false ↔ frozen r v x.source seq x.issuer 5 = false ∧
      frozen r v x.destination seq x.issuer 5 = false := by
  simp [anyFrozen,frozen,and_assoc,and_comm,and_left_comm]

theorem eligible :
    gate x (project r v seq x f) = 0 ↔
      legacy r v.auth x.source 5 (.mpt seq x.issuer) = 0 ∧
      legacy r v.auth x.destination 5 (.mpt seq x.issuer) = 0 ∧
      Through r v.rights x.source x.destination 5 (.mpt seq x.issuer) ∧
      f.deposit = 0 ∧ (holders x = true →
        frozen r v x.source seq x.issuer 5 = false ∧ frozen r v x.destination seq x.issuer 5 = false) := by
  simp only [gate_iff,project,transfer_iff,pair]

theorem issue_required (ok : gate x (project r v seq x f) = 0) :
    ∃ i, v.auth.issue seq x.issuer = some i := by
  cases q : v.auth.issue seq x.issuer with
  | some a => exact ⟨_,rfl⟩
  | none =>
    have e := (eligible.mp ok).1
    rw [MptEndpointPolicy.auth_absent q] at e
    contradiction

theorem endpoint (own : x.source = x.issuer ∨ x.destination = x.issuer) (f : Facts) :
    rate x f = one ∧ (f.sourceAuth = 0 → f.destinationAuth = 0 → f.transfer = 0 →
      gate x f = f.deposit) := by
  rcases own with own|own <;> simp [rate,holders,own,gate] <;>
    intro x y z <;> simp [x,y,z] <;> omega

theorem lower (r : Activation.Rules) (v : View) (seq : Nat) (x : Request) (f : Facts) :
    one ≤ rate x (project r v seq x f) :=
  rate_lower (Nat.le_add_right one _) x

theorem bound (ok : StepPolicyFees.Bounded v.fees) :
    one ≤ rate x (project r v seq x f) ∧ rate x (project r v seq x f) ≤ 1500000000 := by
  refine ⟨lower _ _ _ _ _,?_⟩
  cases h : v.fees.fee seq x.issuer with
  | none => simp [rate,project,StepPolicyFees.base,h,one,StepPolicy.one]
  | some a =>
    have := ok.2 _ _ _ h
    simp only [rate,project,StepPolicyFees.base,h,Option.getD_some,StepPolicy.one,one]
    split <;> omega

theorem allowed (fix : (ofRules r).cleanup = true) (b : x.budget ≤ ceiling) (w : 0 < x.want)
    (a : (run (ofRules r) x (project r v seq x f)).code = 0) :
    (∃ i, v.auth.issue seq x.issuer = some i) ∧
    Through r v.rights x.source x.destination 5 (.mpt seq x.issuer) ∧ f.deposit = 0 ∧
    (holders x = true → anyFrozen r v seq x = false) := by
  have p := ((LegacyMptResult.main fix (lower r v seq x f) b w).mp a).1
  have h := (eligible.mp p).2.2
  exact ⟨issue_required p,h.1,h.2.1,fun u => pair.mpr (h.2.2 u)⟩

end XRPL.LegacyMptPolicy
