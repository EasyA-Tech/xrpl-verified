import CredOrigin
import CredDispatch
import CredDomainPolicy

/-! A state and partial history for credential effects. A failed replay of
    deletion after a reset leaves the projection unresolved. -/
namespace XRPL.CredBook
open CredActions CredOrigin CredCleanup

structure Event where
  x : Packet
  rules : Activation.Rules
  request : GateDispatch.Request
  validity : CommonFlight.Validity
  facts : Facts
  again : Facts
  route : Route

def slot (e : Event) := key e.x
def active (e : Event) := CredDispatch.run e.rules e.request e.validity e.x

structure State where
  rows : Key → Option Row
  log : Key → List Write

def initial : State := ⟨fun _ => none,fun _ => []⟩

def Good (s : State) :=
  ∀ k, AtKey k (s.rows k) ∧ Holds (s.rows k) (s.log k)

def runOne (s : State) (e : Event) : Final :=
  if e.request.dry || active e != 0 then .discarded
  else
    let old := s.rows (slot e)
    let initialResult := execute e.x old (CredDispatch.facts e.rules e.facts)
    post old initialResult e.again e.route

def write (s : State) (e : Event) (out : Result) : State :=
  ⟨fun k => if k = slot e then out.row else s.rows k,
   fun k => if k = slot e then logStep (s.rows k) e.x e.facts out (s.log k) else s.log k⟩

def step (s : State) (e : Event) : Option State :=
  match runOne s e with
  | .uncertain => none
  | .discarded => some s
  | .posted out => some (write s e out)

def finish (s : State) : List Event → Option State
  | [] => some s
  | e::es => (step s e).bind (fun t => finish t es)

variable {s t : State} {e : Event} {k : Key} {r : Row} {es : List Event} {out : Result}

theorem initial_ok : Good initial := fun _ => ⟨at_none,empty rfl _⟩

theorem one_iff : step s e = some t ↔
    (runOne s e = .discarded ∧ t = s) ∨
      ∃ out, runOne s e = .posted out ∧ t = write s e out := by
  cases h : runOne s e <;> simp [step,h,eq_comm]

theorem unresolved : step s e = none ↔ runOne s e = .uncertain := by
  cases h : runOne s e <;> simp [step,h]

theorem submitted (postOK : runOne s e = .posted out) :
    e.request.dry = false ∧ active e = 0 ∧
    post (s.rows (slot e))
      (execute e.x (s.rows (slot e)) (CredDispatch.facts e.rules e.facts))
      e.again e.route = .posted out := by
  unfold runOne at postOK
  split at postOK
  · contradiction
  · next no =>
    simp at no
    exact ⟨no.1,no.2,postOK⟩

theorem preserved (ok : Good s) (bound : Bounded e.x) (h : step s e = some t) : Good t := by
  rcases one_iff.mp h with ⟨_,rfl⟩|⟨out,kept,rfl⟩
  · exact ok
  intro k
  by_cases eq : k = slot e
  · subst k
    simp only [write, if_true]
    obtain ⟨coherent,base⟩ := ok (slot e)
    have postOK := (submitted kept).2.2
    exact ⟨post_preserves coherent postOK, retained_history (f := CredDispatch.facts e.rules e.facts) coherent bound base postOK⟩
  · simp only [write, if_neg eq]
    exact ok k

theorem history (ok : Good s) (bound : ∀ e ∈ es, Bounded e.x)
    (h : finish s es = some t) : Good t := by
  induction es generalizing s with
  | nil =>
    rw [finish] at h
    cases h
    exact ok
  | cons e es ih =>
    obtain ⟨v,g,tail⟩ := Option.bind_eq_some.mp h
    exact ih (preserved ok (bound e List.mem_cons_self) g)
      (fun x m => bound _ (List.mem_cons_of_mem _ m)) tail

theorem frame (off : k ≠ slot e) (h : step s e = some t) :
    t.rows k = s.rows k ∧ t.log k = s.log k := by
  rcases one_iff.mp h with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> simp [write,off]

theorem tracked (ok : Good s) :
    CredDomainPolicy.Consistent s.rows ∧ CredDomainPolicy.Width s.rows :=
  ⟨fun k => (ok k).1,fun k => (ok k).2.1⟩

theorem last (ok : Good s) (found : s.rows k = some r) :
    r.key = k ∧ Well r ∧ History r (s.log k) :=
  ⟨((ok k).1 r found).1, ((ok k).1 r found).2, (ok k).2.2 r found⟩

def eventWrite (e : Event) := (⟨e.x,e.facts.close⟩ : Write)

def changedAt (k : Key) (s : State) (e : Event) : Bool :=
  match runOne s e with
  | .posted out => k == slot e && out.row != s.rows k
  | _ => false

theorem log_step (h : step s e = some t) (k : Key) :
    t.log k = if changedAt k s e then eventWrite e :: s.log k else s.log k := by
  rcases one_iff.mp h with ⟨drop,rfl⟩|⟨out,keep,rfl⟩
  · simp [changedAt,drop]
  by_cases g : k = slot e
  · by_cases eq : out.row = s.rows k <;> simp [write,logStep,changedAt,keep,g,eq,eventWrite] at *
  · simp [write,logStep,changedAt,keep,g]

theorem precise (h : step s e = some t) (k : Key) :
    changedAt k s e = true ↔ t.rows k ≠ s.rows k := by
  rcases one_iff.mp h with ⟨drop,rfl⟩|⟨out,keep,rfl⟩
  · simp [changedAt,drop]
  by_cases g : k = slot e <;> simp [write,changedAt,keep,g]

def source (e : Event) (k : Key) (w : Write) :=
  w = eventWrite e ∧ k = slot e ∧ active e = 0 ∧ e.request.dry = false

theorem from_step (h : step s e = some t) (k : Key) (w : Write) (m : w ∈ t.log k) :
    w ∈ s.log k ∨ source e k w := by
  rw [log_step h] at m
  split at m
  · next changed =>
    rcases List.mem_cons.mp m with eq | old
    · unfold changedAt at changed
      cases g : runOne s e with
      | discarded | uncertain => simp [g] at changed
      | posted out =>
        simp [g] at changed
        obtain ⟨dry,active,_⟩ := submitted g
        exact .inr ⟨eq,changed.1,active,dry⟩
    · exact .inl old
  · exact .inl m

theorem logged (h : finish s es = some t) {w : Write} (m : w ∈ t.log k) :
    w ∈ s.log k ∨ ∃ e ∈ es, source e k w := by
  induction es generalizing s with
  | nil =>
    rw [finish] at h
    cases h
    exact .inl m
  | cons e es ih =>
    obtain ⟨v,g,tail⟩ := Option.bind_eq_some.mp h
    rcases ih tail with old|⟨x,mx,a⟩
    · rcases from_step g k w old with prev|thisStep
      · exact .inl prev
      · exact .inr ⟨e,List.mem_cons_self,thisStep⟩
    · exact .inr ⟨x,List.mem_cons_of_mem _ mx,a⟩

end XRPL.CredBook
