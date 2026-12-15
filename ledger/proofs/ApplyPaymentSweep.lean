import ApplyPaymentCleanup

/-! Resolve matched domain keys in requirement order and link both subjects
    to their cleanup scans, including attempts on an unsuccessful payment. -/
namespace XRPL.ApplyPaymentSweep
open ApplyPaymentCleanup
open CredDomainPolicy (Store)
open ApplyPayment (Packet Facts clean required prepare)
open Activation (Rules)
open DomainAdmission (View Domain Requirement)
open CredentialPolicy (Id Time)
open CredActions (Key UnitOwner Row asPolicy)

structure Ledger where
  close : Nat
  rows : Store
  rule : Option CredDomain.Row
  id : Key → Id
  erase : Key → CredActions.Facts

def view (l : Ledger) := CredDomainPolicy.view l.rows l.close l.rule

def matchKey (l : Ledger) (a : Nat) (req : Requirement) : Option Item :=
  let k : Key := (a,req)
  (l.rows k).map fun row => ⟨l.id k,some row,l.erase k⟩

def collect (l : Ledger) (a : Nat) (d : Domain) := d.required.filterMap (matchKey l a)
def records (l : Ledger) (a : Nat) :=
  ((view l).domain.map (fun d => collect l a d)).getD []

def reason (r : Rules) (l : Ledger) (a : Nat) :=
  match (view l).domain with
  | none => 144
  | some d => if d.owner = a then 0 else verify r (view l).now (records l a)

def facts (r : Rules) (x : Packet) (f : Facts) (l : Ledger) : Facts :=
  {f with
    owner := (view l).domain.map Domain.owner
    senderErr := reason r l x.account
    destinationErr := reason r l x.destination}

def Good (r : Rules) (l : Ledger) (a : Nat) :=
  Normal r (view l).now (records l a)

def givenUp (r : Rules) (l : Ledger) (a : Nat) := releases r (view l).now (records l a)

def released (r : Rules) (x : Packet) (f : Facts) (l : Ledger) :=
  (prepare r x (facts r x f l)).cleanup.flatMap (givenUp r l)

variable {l : Ledger} {r : Rules} {x : Packet} {f : Facts}
  {d : Domain} {a : Nat} {row : Row} {u : UnitOwner}

theorem at_key (l : Ledger) (a : Nat) (d : Domain) :
    before (collect l a d) = DomainAdmission.rows (view l) a d := by
  unfold before collect DomainAdmission.rows
  rw [List.filterMap_filterMap]
  apply CredProof.filtered
  intro k _
  change Option.bind (matchKey l a k) (fun i => i.row.map asPolicy) =
    (l.rows (a,k)).map asPolicy
  cases h : l.rows (a,k) <;> simp [matchKey,h]

theorem included (dom : (view l).domain = some d) {i : Item} :
    i ∈ records l a ↔ ∃ req ∈ d.required, ∃ row, l.rows (a,req) = some row ∧
      i = ⟨l.id (a,req),some row,l.erase (a,req)⟩ := by
  rw [records,dom]
  change i ∈ d.required.filterMap (matchKey l a) ↔ _
  rw [List.mem_filterMap]
  unfold matchKey
  constructor
  · rintro ⟨k,m,h⟩
    cases g : l.rows (a,k) with
    | none => simp [g] at h
    | some v =>
      simp [g] at h
      exact ⟨k,m,v,g,h.symm⟩
  rintro ⟨k,m,v,g,rfl⟩
  exact ⟨k,m,by simp [g]⟩

theorem agreed (ok : Good r l a) :
    reason r l a = DomainAdmission.applyCode (view l) a := by
  cases dom : (view l).domain with
  | none => simp [reason,dom,DomainAdmission.applyCode]
  | some d =>
    rw [reason,dom,DomainAdmission.applyCode,dom]
    have good : Normal r (view l).now (records l a) := ok
    rw [ApplyPaymentCleanup.domain good]
    simp [records,dom,at_key]

theorem same (src : Good r l x.account) (dst : Good r l x.destination) :
    facts r x f l = ApplyPaymentDomain.observe x f (view l) := by
  simp [facts,ApplyPaymentDomain.observe,agreed src,agreed dst]

theorem both (req : required r x = true) (dom : (view l).domain = some d)
    (sender : x.account ≠ d.owner) (dst : x.destination ≠ d.owner)
    (diff : x.account ≠ x.destination) :
    released r x f l = givenUp r l x.account ++ givenUp r l x.destination := by
  have owner : (facts r x f l).owner = some d.owner := by simp [facts,dom]
  rw [released,(ApplyPaymentPrefix.projections ..).1,ApplyPaymentPrefix.calls req owner]
  simp [sender,dst,diff]

theorem targets (req : required r x = true) (dom : (view l).domain = some d)
    (ok : ∀ a, a = x.account ∨ a = x.destination → Good r l a) :
    u ∈ released r x f l ↔
    ∃ a, a ≠ d.owner ∧ (a = x.account ∨ a = x.destination) ∧
      ∃ k ∈ d.required, ∃ row, l.rows (a,k) = some row ∧
        CredentialPolicy.expired (view l).now (asPolicy row) = true ∧ CredActions.unitOwner row = u := by
  have owner : (facts r x f l).owner = some d.owner := by simp [facts,dom]
  rw [released,(ApplyPaymentPrefix.projections ..).1,List.mem_flatMap]
  constructor
  · rintro ⟨b,hit,yes⟩
    obtain ⟨ne,one⟩ := (ApplyPaymentPrefix.planned req owner).mp hit
    obtain ⟨i,h,v,row',stale',eq⟩ := (release (ok b one)).mp yes
    obtain ⟨k,m,y,g,rfl⟩ := (included dom).mp h
    cases row'
    exact ⟨b,ne,one,k,m,_,g,stale',eq⟩
  rintro ⟨b,ne,one,k,m,y,g,stale',eq⟩
  refine ⟨b,(ApplyPaymentPrefix.planned req owner).mpr ⟨ne,one⟩,(release (ok b one)).mpr ?_⟩
  exact ⟨_,(included dom).mpr ⟨k,m,y,g,rfl⟩,y,rfl,stale',eq⟩

end XRPL.ApplyPaymentSweep
