import CredAccess

/-! A successful access check identifies the retained domain revision and,
    for non-owners, the issuer and any required subject acceptance. -/
namespace XRPL.CredGrant
open CredAccess CredOrigin
open CredDomainBook (Produced Quiet Authorized)
open CredDomainPolicy (Allowed)
open DomainCredentials (Credential)
open CredActions (expired)

def Consent (es : List Event) (s : State) (k : CredActions.Key) (r : CredActions.Row) :=
  ∃ start older, expired start r.expiry = false ∧ Given es k (issue r start) ∧
    ((r.subject = r.issuer ∧ s.credentials.log k = issue r start :: older) ∨
     (r.subject ≠ r.issuer ∧ ∃ later, expired later r.expiry = false ∧
       Given es k (consent r later) ∧
       s.credentials.log k = consent r later :: issue r start :: older))

def Entitled (es : List Event) (s : State) (close a : Nat) (c : Credential) :=
  let k := CredDomainPolicy.key a c
  ∃ r, s.credentials.rows k = some r ∧ r.subject = a ∧
    r.issuer = c.1.val ∧ r.kind = c.2.map Fin.val ∧ r.accepted = true ∧
    CredActions.owner r = a ∧ (∀ t, r.expiry = some t → close ≤ t) ∧ Consent es s k r

def Revision (es : List Event) (id : Nat) (r : CredDomain.Row) (w : CredDomainBook.Write) :=
  Authorized r.owner w ∧ r.accepted.Perm w.x.accepted ∧
    ∃ before e after, domains es = before ++ e :: after ∧ Event.domain e ∈ es ∧
      Produced (CredDomainBook.run CredDomainBook.initial before) e id w ∧
      Quiet id (CredDomainBook.step (CredDomainBook.run CredDomainBook.initial before) e) after

def Explained (es : List Event) (s : State) (close id a : Nat) :=
  ∃ r w, s.domains.rows id = some r ∧ Revision es id r w ∧
    (r.owner = a ∨ ∃ c ∈ w.x.accepted, Entitled es s close a c)

variable {es : List Event} {s : State} {r : CredDomain.Row}
  {id close a b : Nat} {c : Credential} {k : CredActions.Key} {v : CredActions.Row}

theorem consent_history (ready : Ready es) (done : run initial es = some s)
    (found : s.credentials.rows k = some v) (yes : v.accepted = true) :
    Consent es s k v := by
  have ok := (from_start ready done).1
  obtain ⟨t,older,live,eq⟩ := (CredBook.last ok found).2.2
  refine ⟨t,older,live,?_⟩
  by_cases same : v.subject = v.issuer
  · have old : s.credentials.log k = issue v t :: older := by simpa [yes,same] using eq
    exact ⟨observed done (by rw [old]; exact List.mem_cons_self),.inl ⟨same,old⟩⟩
  · simp [yes,same] at eq
    obtain ⟨u,ok,old⟩ := eq
    exact ⟨observed done (by rw [old]; exact List.mem_cons_of_mem _ List.mem_cons_self),
      .inr ⟨same,u,ok,observed done (by rw [old]; exact List.mem_cons_self),old⟩⟩

theorem entitlement (ready : Ready es) (done : run initial es = some s) :
    CredDomainPolicy.Accepted s.credentials.rows close a c ↔ Entitled es s close a c := by
  constructor
  · intro h
    obtain ⟨v,g,who,iss,kind,yes,owner,live⟩ :=
      CredDomainPolicy.witness (CredBook.tracked (from_start ready done).1).1 h
    exact ⟨v,g,who,iss,kind,yes,owner,live,consent_history ready done g yes⟩
  · rintro ⟨v,g,_,_,_,yes,_,live,_⟩
    exact ⟨v,g,yes,live⟩

theorem latest (done : run initial es = some s) (h : s.domains.rows id = some r) :
    ∃ w, Revision es id r w := by
  rw [(parts done).2] at h
  obtain ⟨before,e,after,w,eq,created,quiet,auth,p⟩ := CredDomainBook.last_authorized h
  exact ⟨w,auth,p,before,e,after,eq,domain_mem (by rw [eq]; simp),created,quiet⟩

theorem exact (ready : Ready es) (done : run initial es = some s) (now : close < 2^32) :
    access s close id a = 0 ↔ Explained es s close id a := by
  have ok := from_start ready done
  constructor
  · intro passed
    cases found : s.domains.rows id with
    | none => rw [missing found] at passed; contradiction
    | some r =>
      obtain ⟨w,rev⟩ := latest done found
      refine ⟨r,w,found,rev,?_⟩
      rcases (member ok now found).mp passed with owner | ⟨c,mem,good⟩
      · exact .inl owner
      · exact .inr ⟨c,rev.2.1.mem_iff.mp mem,(entitlement ready done).mp good⟩
  · rintro ⟨r,w,found,rev,why⟩
    apply (member ok now found).mpr
    rcases why with who|⟨c,mem,proof⟩
    · exact .inl who
    · exact .inr ⟨c,rev.2.1.mem_iff.mpr mem,(entitlement ready done).mpr proof⟩

theorem both (ready : Ready es) (done : run initial es = some s) (now : close < 2^32) :
    pair s close id a b = 0 ↔ Explained es s close id a ∧ Explained es s close id b := by
  rw [pair_iff,exact ready done now,exact ready done now]

theorem earlier {earlier : Nat} (ok : Supported s) (now : close < 2^32)
    (le : earlier ≤ close) (yes : access s close id a = 0) :
    access s earlier id a = 0 := by
  cases h : s.domains.rows id with
  | none => rw [missing h] at yes; contradiction
  | some r =>
    apply (member ok (Nat.lt_of_le_of_lt le now) h).mpr
    rcases (member ok now h).mp yes with own|⟨req,m,v,hit,accepted,live⟩
    · exact .inl own
    · exact .inr ⟨req,m,v,hit,accepted,fun t eq => Nat.le_trans le (live t eq)⟩

theorem revoked (ok : Supported s) (now : close < 2^32) (h : s.domains.rows id = some r)
    (outside : r.owner ≠ a) (all : ∀ c ∈ r.accepted, ∀ v,
      s.credentials.rows (CredDomainPolicy.key a c) = some v →
      v.accepted = false ∨ ∃ t, v.expiry = some t ∧ t < close) :
    access s close id a ≠ 0 := by
  intro yes
  rcases (member ok now h).mp yes with own|⟨req,m,v,hit,accepted,live⟩
  · exact outside own
  rcases all req m v hit with no|⟨t,eq,late⟩
  · simp [accepted] at no
  · exact (Nat.not_le.mpr late) (live t eq)

theorem only_one (ok : Supported s) (now : close < 2^32) (h : s.domains.rows id = some r)
    (outside : r.owner ≠ a) (one : r.accepted = [c])
    (found : s.credentials.rows (CredDomainPolicy.key a c) = some v) :
    access s close id a = 0 ↔ v.accepted = true ∧ (∀ t, v.expiry = some t → close ≤ t) := by
  rw [member ok now h]
  simp [Allowed,one,outside,CredDomainPolicy.Accepted,found]

end XRPL.CredGrant
