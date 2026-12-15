import DelegateDispatch
import DelegateGrant
import DelegatePolicy

/-! Retained DelegateSet events on a shared table indexed by authorizing
    account and delegate. Each event has its own amendment snapshot. -/
namespace XRPL.DelegateBook
open DelegateSet

structure Event where
  x : Packet
  rules : Activation.Rules
  request : GateDispatch.Request
  validity : CommonFlight.Validity
  facts : Facts
  retain : Bool

def slot (e : Event) := key e.x

abbrev State := Key → Option Row
def empty : State := fun _ => none
def table (s : State) : DelegateGrant.Table := fun a d => s (a,d)

def result (s : State) (e : Event) :=
  DelegateDispatch.evaluate e.rules e.request e.validity e.x (s (slot e)) e.facts

def kept (s : State) (e : Event) :=
  e.retain && !e.request.dry && (result s e).code == 0

def step (s : State) (e : Event) : State :=
  fun k => if k = slot e ∧ kept s e then (result s e).row else s k

def run (s : State) (es : List Event) := es.foldl step s

def Sound (s : State) := ∀ k, AtKey k (s k) ∧ Well (s k)

def Quiet (s : State) (k : Key) : List Event → Prop
  | [] => True
  | e::es => (k = slot e → kept s e = false) ∧ Quiet (step s e) k es

def Latest (s : State) (k : Key) (es : List Event) (e : Event) :=
  ∃ pre post, es = pre ++ e::post ∧ k = slot e ∧ kept (run s pre) e = true ∧
    Quiet (step (run s pre) e) k post

def rights (s : State) (k : Key) := ((s k).map Row.permissions).getD []

variable {s : State} {k : Key} {e : Event} {es : List Event} {r : Row}

theorem fresh : Sound empty := by simp [Sound,empty,AtKey,Well]

theorem kept_iff : kept s e = true ↔ e.retain = true ∧ e.request.dry = false ∧
    (result s e).code = 0 := by simp [kept,and_assoc]

theorem stages (yes : kept s e = true) :
    DelegateDispatch.run e.rules e.request e.validity e.x = 0 ∧
    execute e.rules e.x (s (slot e)) e.facts = result s e := by
  have code := (kept_iff.mp yes).2.2
  unfold result DelegateDispatch.evaluate at *
  split at code
  · next bad => exact (bad code).elim
  · next good =>
    have eq := Decidable.not_not.mp good
    exact ⟨eq,by simp [eq]⟩

theorem authority (yes : kept s e = true) :
    e.request.tx.delegate = none ∧ e.x.account ≠ e.x.authorize ∧
    e.x.permissions.length ≤ 10 ∧ e.x.permissions.Nodup ∧
    ∀ p ∈ e.x.permissions, DelegateRegistry.delegable e.rules p = true := by
  obtain ⟨pass,eq⟩ := stages yes
  have applied : (execute e.rules e.x (s (slot e)) e.facts).code = 0 :=
    by rw [eq]; exact (kept_iff.mp yes).2.2
  obtain ⟨len,ne,rest⟩ := (flight_iff _ _).mp (execute_iff.mp applied).1
  exact ⟨(DelegateDispatch.flags_and_origin pass).1,ne,len,rest⟩

theorem preserved (ok : Sound s) (e : Event) : Sound (step s e) := by
  intro k
  unfold step
  split
  · next h =>
    rw [h.1]
    exact DelegateDispatch.dispatch_preserves (ok (slot e)).1 (ok (slot e)).2
  · exact ok k

theorem history (ok : Sound s) (es : List Event) : Sound (run s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons e es ih => exact ih (preserved ok e)

theorem frame (off : k ≠ slot e) : step s e k = s k := by simp [step,off]

theorem quiet (q : Quiet s k es) : run s es k = s k := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change run (step s e) es k = _
    have avoid : ¬(k = slot e ∧ kept s e = true) := by
      rintro ⟨a,b⟩
      have := q.1 a
      simp_all
    rw [ih q.2,step,if_neg avoid]

theorem last_or_none (s : State) (es : List Event) (k : Key) :
    Quiet s k es ∨ ∃ e, Latest s k es e := by
  induction es generalizing s with
  | nil => exact .inl trivial
  | cons head tail ih =>
    rcases ih (step s head) with still|⟨e,before,after,eq,place,yes,none⟩
    · by_cases h : k = slot head ∧ kept s head = true
      · exact .inr ⟨head,[],tail,rfl,h.1,h.2,still⟩
      · refine .inl ⟨fun eq => ?_,still⟩
        cases g : kept s head <;> simp_all
    · exact .inr ⟨e,head::before,after,by simp [eq],place,yes,none⟩

theorem replacement (yes : kept s e = true) :
    rights (step s e) (slot e) = e.x.permissions ∧
    (step s e (slot e) = none ↔ e.x.permissions = []) := by
  have g : Effect e.x e.facts (s (slot e)) (result s e) :=
    DelegateDispatch.dispatch_effect
  have ok := (kept_iff.mp yes).2.2
  rw [rights,step,if_pos (And.intro rfl yes)]
  generalize result s e = out at ok g ⊢
  generalize s (slot e) = old at g
  cases g <;> simp_all [fail,create]

theorem latest_rights (last : Latest s k es e) :
    rights (run s es) k = e.x.permissions ∧
    (run s es k = none ↔ e.x.permissions = []) := by
  rcases last with ⟨pre,post,rfl,rfl,hit,calm⟩
  rw [show run s (pre ++ e::post) = run (step (run s pre) e) post by simp [run],
      rights,quiet calm]
  exact replacement hit

theorem latest_authority (last : Latest s k es e) :
    k = slot e ∧ e.request.tx.delegate = none ∧ e.x.account ≠ e.x.authorize ∧
    e.x.permissions.length ≤ 10 ∧ e.x.permissions.Nodup ∧
    ∀ p ∈ e.x.permissions, DelegateRegistry.delegable e.rules p = true := by
  obtain ⟨_,_,_,atKey,hit,_⟩ := last
  exact ⟨atKey,authority hit⟩

theorem latest (live : run empty es k = some r) :
    ∃ e, Latest empty k es e ∧ e.x.permissions = r.permissions := by
  rcases last_or_none empty es k with q|⟨e,last⟩
  · rw [quiet q] at live
    contradiction
  · refine ⟨e,last,?_⟩
    rw [← (latest_rights last).1,rights,live]
    rfl

theorem no_write (s : State) (e : Event)
    (h : e.retain = false ∨ e.request.dry = true ∨ (result s e).code ≠ 0) :
    step s e = s := by
  have bad : kept s e ≠ true := by
    intro hit
    obtain ⟨a,b,c⟩ := kept_iff.mp hit
    rcases h with h|h|h
    · exact Bool.false_ne_true (h.symm.trans a)
    · exact Bool.false_ne_true (b.symm.trans h)
    exact h c
  funext k
  simp [step,bad]


end XRPL.DelegateBook
