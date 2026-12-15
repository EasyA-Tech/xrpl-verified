import CredBuild

/-! Access decisions made from the actual recovered credential and domain
    projections. Proofs are the paths of the generated canonical tree. -/
namespace XRPL.CredProof
open CredAccess CredBuild CredTree CredStore
open SHAMap (Tree root walk verifyProofPath)

noncomputable def recoverAt (t : Tree) (k : Slot) :=
  (verifyProofPath SHAHalf.hash (address k) (root SHAHalf.hash t)
    (walk SHAHalf.hash (address k) 0 t).reverse).bind (decode k)

noncomputable def rule (t : Tree) (id : Nat) :=
  match recoverAt t (.inr id) with
  | some (.inr r) => some r
  | _ => none

noncomputable def credentialsAt (t : Tree) (k : CredActions.Key) :=
  match recoverAt t (.inl k) with
  | some (.inl r) => some r
  | _ => none

noncomputable def read (t : Tree) (close id : Nat) :=
  CredDomainPolicy.view (credentialsAt t) close (rule t id)

def Covered (D : Scope) (s : State) (id a : Nat) :=
  D (.inr id) ∧ ∀ r, s.domains.rows id = some r →
    ∀ req ∈ (CredDomain.policyRow r).required, D (.inl (a,req.1,req.2))

variable {s : State} {t : Tree} {id close a b : Nat} {D : Scope} {xs : Items}

theorem read_domain (z : Linked D s t) (mem : D (.inr id)) :
    rule t id = s.domains.rows id := by
  have eq : recoverAt t (.inr id) = cell s (.inr id) := recover z mem
  cases g : s.domains.rows id <;> simp [rule,eq,cell,g]

theorem read_credential {k : CredActions.Key} (z : Linked D s t) (mem : D (.inl k)) :
    credentialsAt t k = s.credentials.rows k := by
  have eq : recoverAt t (.inl k) = cell s (.inl k) := recover z mem
  cases g : s.credentials.rows k <;> simp [credentialsAt,eq,cell,g]

theorem filtered {α β : Type} {f g : α → Option β} {l : List α}
    (same : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons,List.filterMap_cons,same x List.mem_cons_self,
      ih (fun a h => same a (List.mem_cons_of_mem _ h))]

theorem same_code (z : Linked D s t) (cover : Covered D s id a) :
    DomainAdmission.applyCode (read t close id) a = access s close id a := by
  have dom := read_domain z cover.1
  cases eq : s.domains.rows id with
  | none => simp [access,read,view,CredDomainPolicy.view,dom,eq,DomainAdmission.applyCode]
  | some r =>
    have same : DomainAdmission.rows (read t close id) a (CredDomain.policyRow r) =
        DomainAdmission.rows (view s close id) a (CredDomain.policyRow r) := by
      apply filtered
      intro req m
      simp only [read,view,CredDomainPolicy.view,read_credential z (cover.2 r eq req m)]
    have a1 : (read t close id).domain = some (CredDomain.policyRow r) := by
      simp [read,CredDomainPolicy.view,dom,eq]
    have a2 : (view s close id).domain = some (CredDomain.policyRow r) := by
      simp [view,CredDomainPolicy.view,eq]
    simp only [access,DomainAdmission.applyCode,a1,a2,same]
    rfl

theorem combined (sep : Apart D) (inputs : Valid D xs)
    (h : save initial .empty xs = some (s,t)) (now : close < 2^32)
    (ca : Covered D s id a) (cb : Covered D s id b) :
    Mutation.canonical t ∧
    DomainAdmission.applyCode (read t close id) a = access s close id a ∧
    DomainAdmission.applyCode (read t close id) b = access s close id b ∧
    (DomainAdmission.applyPair (read t close id) a b = 0 ↔
      CredGrant.Explained (actions xs) s close id a ∧ CredGrant.Explained (actions xs) s close id b) := by
  have z := (finished sep inputs h).1
  have who (actor : Nat) (cov : Covered D s id actor) :
      DomainAdmission.applyCode (read t close id) actor = 0 ↔
        CredGrant.Explained (actions xs) s close id actor := by
    rw [same_code z cov]
    exact CredGrant.exact (ready inputs) (parsed h) now
  exact ⟨z.1,same_code z ca,same_code z cb,by
    rw [DomainAdmission.apply_pair,← DomainAdmission.exact_member,
      ← DomainAdmission.exact_member,who a ca,who b cb]⟩

theorem reconcile (p : CredActions.UnitOwner → Bool)
    (h : save initial .empty xs = some (s,t)) (bounds : Ready (actions xs))
    {keys : List CredActions.Key} {ids : List Nat} (nk : keys.Nodup) (nd : ids.Nodup)
    (creds : ∀ e ∈ credentials (actions xs), CredBook.slot e ∈ keys)
    (sets : ∀ e ∈ domains (actions xs), CredDomainBook.target e ∈ ids) :
    (CredCount.journal p CredBook.initial (credentials (actions xs))).map
      (fun n => n + CredDomainBook.journal p CredDomainBook.initial (domains (actions xs))) =
      some (CredCount.total p s.credentials keys + CredDomainBook.total p s.domains ids) := by
  obtain ⟨c,d⟩ := parts (parsed h)
  have sum := (CredCount.from_empty p c nk (fun e m => ⟨bounds e m,creds e m⟩)).1
  rw [sum,CredDomainBook.burden p nd sets,d]
  rfl

end XRPL.CredProof
