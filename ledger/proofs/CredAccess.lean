import CredCount
import CredDomainBook

/-! Interleaving domain writes and credential writes. Both histories see their
    own latest state. An access query reads both projections at the same point. -/
namespace XRPL.CredAccess

inductive Event where
  | credential (e : CredBook.Event)
  | domain (e : CredDomainBook.Event)

structure State where
  credentials : CredBook.State
  domains : CredDomainBook.State

def initial : State := ⟨CredBook.initial,CredDomainBook.initial⟩

def step (s : State) : Event → Option State
  | .credential e => (CredBook.step s.credentials e).map fun c => {s with credentials := c}
  | .domain e => some {s with domains := CredDomainBook.step s.domains e}

def run (s : State) : List Event → Option State
  | [] => some s
  | e::es => (step s e).bind (fun t => run t es)

def credentials : List Event → List CredBook.Event
  | [] => []
  | .credential e :: es => e :: credentials es
  | .domain _ :: es => credentials es

def domains : List Event → List CredDomainBook.Event
  | [] => []
  | .domain e :: es => e :: domains es
  | .credential _ :: es => domains es

def Ready (es : List Event) := ∀ e ∈ credentials es, CredOrigin.Bounded e.x

def Supported (s : State) :=
  CredBook.Good s.credentials ∧ CredDomainBook.Backed s.domains

def view (s : State) (close id : Nat) :=
  CredDomainPolicy.view s.credentials.rows close (s.domains.rows id)

def access (s : State) (close id a : Nat) := DomainAdmission.applyCode (view s close id) a

def pair (s : State) (close id a b : Nat) := DomainAdmission.applyPair (view s close id) a b

variable {s t : State} {es : List Event} {id close a b : Nat} {r : CredDomain.Row}

theorem decompose (s : State) (es : List Event) :
    run s es = (CredBook.finish s.credentials (credentials es)).map
      (fun c => ⟨c,CredDomainBook.run s.domains (domains es)⟩) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | credential e =>
      cases h : CredBook.step s.credentials e with
      | none => simp [credentials,run,step,h,CredBook.finish]
      | some z =>
        simp only [credentials,domains,run,step,h,CredBook.finish,Option.map_some,Option.some_bind]
        exact ih ⟨z,s.domains⟩
    | domain e =>
      exact ih ⟨s.credentials,CredDomainBook.step s.domains e⟩

theorem parts (h : run s es = some t) :
    CredBook.finish s.credentials (credentials es) = some t.credentials ∧
      t.domains = CredDomainBook.run s.domains (domains es) := by
  rw [decompose] at h
  cases g : CredBook.finish s.credentials (credentials es) <;> rw [g] at h
  · contradiction
  · cases h
    exact ⟨rfl,rfl⟩

theorem ambiguity : run s es = none ↔
    CredBook.finish s.credentials (credentials es) = none := by simp [decompose]

theorem preserved (ok : Supported s) (bounds : Ready es) (done : run s es = some t) :
    Supported t := by
  obtain ⟨cr,dr⟩ := parts done
  exact ⟨CredBook.history ok.1 bounds cr,dr.symm ▸ CredDomainBook.repeated ok.2 _⟩

theorem initial_ok : Supported initial := ⟨CredBook.initial_ok,CredDomainBook.initial_ok⟩

theorem from_start (bounds : Ready es) (done : run initial es = some t) :
    Supported t := preserved initial_ok bounds done

theorem pair_iff : pair s close id a b = 0 ↔
    access s close id a = 0 ∧ access s close id b = 0 := by
  simp only [pair,access,DomainAdmission.apply_pair,DomainAdmission.exact_member]

theorem member (ok : Supported s) (now : close < 2^32) (found : s.domains.rows id = some r) :
    access s close id a = 0 ↔
      CredDomainPolicy.Allowed s.credentials.rows close a r.owner r.accepted := by
  unfold access view
  rw [found]
  exact CredDomainPolicy.apply_iff now (CredBook.tracked ok.1).2

theorem missing (abs : s.domains.rows id = none) : access s close id a = 144 := by
  simp [access,view,CredDomainPolicy.view,abs,DomainAdmission.applyCode]

theorem cred_mem {e : CredBook.Event} (m : e ∈ credentials es) : Event.credential e ∈ es := by
  induction es with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | domain _ => exact List.mem_cons_of_mem _ (ih m)
    | credential c =>
      rcases List.mem_cons.mp m with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)

theorem domain_mem {e : CredDomainBook.Event} (m : e ∈ domains es) : Event.domain e ∈ es := by
  induction es with
  | nil => contradiction
  | cons x xs ih =>
    cases x with
    | credential _ => exact List.mem_cons_of_mem _ (ih m)
    | domain c =>
      rcases List.mem_cons.mp m with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)

def Given (es : List Event) (k : CredActions.Key) (w : CredOrigin.Write) :=
  ∃ e, Event.credential e ∈ es ∧ CredBook.source e k w

theorem observed (done : run initial es = some t)
    {k : CredActions.Key} {w : CredOrigin.Write} (m : w ∈ t.credentials.log k) :
    Given es k w := by
  rcases CredBook.logged (parts done).1 m with old|⟨e,hit,law⟩
  · contradiction
  · exact ⟨e,cred_mem hit,law⟩

end XRPL.CredAccess
