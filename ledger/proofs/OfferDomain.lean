import OfferAdmission
import CredAccess

/-! OfferCreate's legacy membership test, deferred expiry and application review.
    The review assumes all requested credential removals succeed. -/
namespace XRPL.OfferDomain
open OfferCreate
open Activation (Rules enabled Active enabled_iff)
open AmendmentTable (fixCleanup3_2_0 fixCleanup3_4_0)
open CredAccess (State access view)

def facts (r : Rules) (x : Packet) (f : Facts) (s : State) : Facts :=
  match x.domain with
  | none => f
  | some id =>
    let v := view s f.close id
    {f with
      domainOwner := v.domain.map DomainAdmission.Domain.owner
      validDomain := DomainAdmission.domainCode v x.account
      inDomain := DomainAdmission.legacy v x.account (enabled r fixCleanup3_2_0.id) (id == 0)}

def review (r : Rules) (x : Packet) (f : Facts) (s : State) : Int :=
  match x.domain with
  | none => 0
  | some id =>
    if enabled r fixCleanup3_4_0.id then access s f.close id x.account else 0

variable {r : Rules} {x : Packet} {f : Facts} {s : State} {id : Nat}

theorem current (dom : x.domain = some id) (on : Active r fixCleanup3_4_0.id) :
    domainCheck r x (facts r x f s) = 0 ↔
    access s f.close id x.account = 0 ∨ access s f.close id x.account = 148 := by
  rw [access, ← DomainAdmission.suppressed]
  cases h : (view s f.close id).domain with
  | none => simp [domainCheck,facts,DomainAdmission.current,dom,h,enabled_iff.mpr on]
  | some d =>
    by_cases own : d.owner = x.account <;>
      by_cases ok : DomainAdmission.domainCode (view s f.close id) x.account = 0 <;>
      simp [domainCheck,facts,DomainAdmission.current,dom,h,enabled_iff.mpr on,own,ok]

theorem legacy (dom : x.domain = some id) (off : ¬Active r fixCleanup3_4_0.id) :
    domainCheck r x (facts r x f s) = 0 ↔
    (Active r fixCleanup3_2_0.id → id ≠ 0) ∧ access s f.close id x.account = 0 := by
  simp [domainCheck,facts,dom,enabled_iff,off,DomainAdmission.old_member,access,
    DomainAdmission.exact_member]

theorem unscoped (none : x.domain = none) :
    domainCheck r x (facts r x f s) = 0 ∧ review r x f s = 0 := by
  simp [domainCheck,review,none]

theorem exact (dom : x.domain = some id) (pass : flight r x = 0) :
    domainCheck r x (facts r x f s) = 0 ↔
    access s f.close id x.account = 0 ∨
      (Active r fixCleanup3_4_0.id ∧ access s f.close id x.account = 148) := by
  by_cases h : Active r fixCleanup3_4_0.id
  · simpa [h] using current (f := f) (s := s) dom h
  · have nz : Active r fixCleanup3_2_0.id → id ≠ 0 := by
      intro active eq
      exact (OfferAdmission.flight_iff.mp pass).2.1 active (dom.trans (congrArg some eq))
    simp [legacy dom h,h]
    exact fun _ => nz

theorem ready (dom : x.domain = some id) (pass : flight r x = 0) :
    domainCheck r x (facts r x f s) = 0 ∧ review r x f s = 0 ↔
    access s f.close id x.account = 0 := by
  rw [exact dom pass]
  by_cases h : Active r fixCleanup3_4_0.id <;>
    simp [review,dom,enabled_iff,h]
  exact Or.inl

theorem member (dom : x.domain = some id) (pass : flight r x = 0)
    (supported : CredAccess.Supported s) (now : f.close < 2^32)
    {row : CredDomain.Row} (found : s.domains.rows id = some row) :
    domainCheck r x (facts r x f s) = 0 ∧ review r x f s = 0 ↔
    CredDomainPolicy.Allowed s.credentials.rows f.close x.account row.owner row.accepted :=
  (ready dom pass).trans (CredAccess.member supported now found)

theorem missing (dom : x.domain = some id) (absent : s.domains.rows id = none) :
    domainCheck r x (facts r x f s) = 139 := by
  cases on : enabled r fixCleanup3_4_0.id <;>
    simp [domainCheck,facts,dom,on,view,CredDomainPolicy.view,absent,DomainAdmission.legacy]

theorem delayed (ok : claim r x (facts r x f s) = 0) :
    review r x f s = 0 ∨ review r x f s = 148 := by
  obtain ⟨_,_,_,_,_,_,_,_,domain,_⟩ := OfferAdmission.claim_iff.mp ok
  cases h : x.domain with
  | none => simp [review,h]
  | some d =>
    by_cases on : Active r fixCleanup3_4_0.id
    · simpa [review,h,enabled_iff,on] using (current h on).mp domain
    · simp [review,h,enabled_iff,on]

theorem retained_member (dom : x.domain = some id) (pass : flight r x = 0)
    (ok : claim r x (facts r x f s) = 0) (go : review r x f s = 0)
    {es : List CredAccess.Event} (bounded : CredAccess.Ready es)
    (done : CredAccess.run CredAccess.initial es = some s) (now : f.close < 2^32)
    {row : CredDomain.Row} (found : s.domains.rows id = some row) :
    CredDomainPolicy.Allowed s.credentials.rows f.close x.account row.owner row.accepted := by
  obtain ⟨_,_,_,_,_,_,_,_,domain,_⟩ := OfferAdmission.claim_iff.mp ok
  exact (member dom pass (CredAccess.from_start bounded done) now found).mp ⟨domain,go⟩


end XRPL.OfferDomain
