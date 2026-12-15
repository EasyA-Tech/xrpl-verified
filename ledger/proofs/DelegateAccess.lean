import DelegateFlow

/-! Resolve both domain queries from the projected state tree. Every
    credential write cited by a successful query, and the domain revision,
    can be placed after its own admission in the mixed history. -/
namespace XRPL.DelegateAccess
open DelegateFlow CredAccess
open CredOrigin (issue consent)
open CredDomainBook (Produced Authorized Quiet)
open CredTree (Scope Apart)
open CredProof (read Covered)
open CredBuild (Valid save)

def Source (xs : Batch) (k : CredActions.Key) (w : CredOrigin.Write) :=
  ∃ e m, Prior xs (.credential e m) ∧ CredBook.source e k w

def Consent (xs : Batch) (s : State) (k : CredActions.Key) (r : CredActions.Row) :=
  ∃ start older, CredActions.expired start r.expiry = false ∧ Source xs k (issue r start) ∧
    ((r.subject = r.issuer ∧ s.credentials.log k = issue r start :: older) ∨
     (r.subject ≠ r.issuer ∧ ∃ later, CredActions.expired later r.expiry = false ∧
       Source xs k (consent r later) ∧
       s.credentials.log k = consent r later :: issue r start :: older))

def Entitled (xs : Batch) (s : State) (close a : Nat) (c : DomainCredentials.Credential) :=
  let k := CredDomainPolicy.key a c
  ∃ r, s.credentials.rows k = some r ∧ r.subject = a ∧
    r.issuer = c.1.val ∧ r.kind = c.2.map Fin.val ∧ r.accepted = true ∧
    CredActions.owner r = a ∧ (∀ t, r.expiry = some t → close ≤ t) ∧ Consent xs s k r

def Revision (xs : Batch) (id : Nat) (r : CredDomain.Row) (w : CredDomainBook.Write) :=
  Authorized r.owner w ∧ r.accepted.Perm w.x.accepted ∧
    ∃ before e after, domains (actions xs) = before ++ e :: after ∧
      (∃ q v m, Prior xs (.domain q v e m)) ∧
      Produced (CredDomainBook.run CredDomainBook.initial before) e id w ∧
      Quiet id (CredDomainBook.step (CredDomainBook.run CredDomainBook.initial before) e) after

def Qualified (xs : Batch) (s : State) (close id a : Nat) :=
  ∃ r w, s.domains.rows id = some r ∧ Revision xs id r w ∧
    (r.owner = a ∨ ∃ c ∈ w.x.accepted, Entitled xs s close a c)

variable {xs : Batch} {s : State} {id close a b : Nat} {t : SHAMap.Tree} {D : Scope}

theorem source {k : CredActions.Key} {w : CredOrigin.Write} :
    Given (actions xs) k w ↔ Source xs k w := by
  constructor
  · rintro ⟨e,mem,h⟩
    obtain ⟨m,hit⟩ := admitted_credential.mp mem
    exact ⟨e,m,hit,h⟩
  rintro ⟨e,m,hit,h⟩
  exact ⟨e,admitted_credential.mpr ⟨m,hit⟩,h⟩

theorem qualified : CredGrant.Explained (actions xs) s close id a ↔
    Qualified xs s close id a := by
  simp only [CredGrant.Explained,CredGrant.Entitled,CredGrant.Revision,CredGrant.Consent,
    Qualified,Entitled,Revision,Consent,source,admitted_domain]

theorem access_iff (ready : Ready (actions xs)) (done : run initial (actions xs) = some s)
    (now : close < 2^32) : access s close id a = 0 ↔ Qualified xs s close id a :=
  (CredGrant.exact ready done now).trans qualified

theorem combined (sep : Apart D) (inputs : Valid D (items xs))
    (done : save initial .empty (items xs) = some (s,t)) (now : close < 2^32)
    (ca : Covered D s id a) (cb : Covered D s id b) :
    Mutation.canonical t ∧
    DomainAdmission.applyCode (read t close id) a = access s close id a ∧
    DomainAdmission.applyCode (read t close id) b = access s close id b ∧
    (DomainAdmission.applyPair (read t close id) a b = 0 ↔
      Qualified xs s close id a ∧ Qualified xs s close id b) := by
  obtain ⟨can,first,second,pair⟩ := CredProof.combined sep inputs done now ca cb
  exact ⟨can,first,second,pair.trans (and_congr qualified qualified)⟩


end XRPL.DelegateAccess
