import BookStepGate

/-! Callback provenance throughout AMM selection and the order-book loop.
    Once any callback has been entered, the current quality cannot change. -/
namespace XRPL.BookStepTrace
open BookStep BookStepGate
open Activation (Rules)
variable {r : Rules} {c : Context} {m : Math} {o : Offer} {s z : State}
  {a : Call} {xs : List Next} {pool : Option Offer} {os : List Offer}

def Source (r : Rules) (c : Context) (m : Math) (os : List Offer) (s : State) :=
  (s.attempted = true ↔ s.calls ≠ []) ∧
  ∀ a ∈ s.calls, ∃ o ∈ os, ∃ before, Eligible r c m before o a ∧ s.current = some o.quality

def listed (xs : List Next) (pool : Option Offer) :=
  pool.toList ++ xs.filterMap Next.tip

theorem empty (r : Rules) (c : Context) (m : Math) (os : List Offer) :
    Source r c m os {} := by simp [Source]

theorem frame (old : Source r c m os s) (attempted : z.attempted = s.attempted)
    (same : z.calls = s.calls) (fixed : s.attempted = true → z.current = s.current) :
    Source r c m os z := by
  rw [Source,attempted,same]
  refine ⟨old.1,?_⟩
  intro a h
  obtain ⟨o,mem,prior,ok,eq⟩ := old.2 a h
  have started := old.1.mpr (by intro e;rw [e] at h;contradiction)
  exact ⟨o,mem,prior,ok,(fixed started).trans eq⟩

theorem head (old : Source r c m os s) (o : Offer) :
    Source r c m os (here s o) := by
  apply frame old <;> unfold here <;> split <;> try rfl
  next absent =>
    intro h
    obtain ⟨a,mem⟩ := List.exists_mem_of_ne_nil s.calls (old.1.mp h)
    obtain ⟨_,_,_,_,eq⟩ := old.2 a mem
    simp [eq] at absent
  next => exact fun _ => rfl

theorem removed (old : Source r c m os s) (o : Offer) (force : Bool) :
    Source r c m os (remove s o force).state :=
  frame old rfl rfl (fun live => BookStepGate.fixed live force)

theorem exception_state (old : Source r c m os s) (o : Offer) (entered : Bool) :
    Source r c m os (exception r s o entered).state := by
  unfold exception
  split
  · exact removed old _ _
  · exact frame old rfl rfl (fun _ => rfl)

theorem current (yes : Eligible r c m s o a) : (here s o).current = some o.quality := by
  rcases yes.1 with eq|eq <;> simp [here,select,eq]

theorem enter (old : Source r c m os s) (inList : o ∈ os) (yes : Eligible r c m s o a) :
    Source r c m os (callback r (here s o) o a).state := by
  have now := head old o
  let live := {(here s o) with attempted := true,calls := (here s o).calls ++ [a]}
  have active : Source r c m os live := by
    constructor
    · simp [live]
    · intro z h
      rcases List.mem_append.mp h with before|last
      · exact now.2 z before
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨o,inList,s,yes,current yes⟩
  rw [callback]
  cases o.callback with
  | none => exact exception_state active _ _
  | some b => exact active

theorem executed (old : Source r c m os s) (mem : o ∈ os) :
    Source r c m os (execute r c m s o).state := by
  rw [split_action]
  cases g : move r c m s o with
  | stop => exact head old o
  | drop force => exact removed (head old o) _ _
  | overflow => exact exception_state (head old o) _ _
  | enter a => exact enter old mem (moved.mp g)

theorem market (old : Source r c m os s) (mem : ∀ o ∈ pool, o ∈ os)
    (q : Option Nat) : Source r c m os (amm r c m s q pool).state := by
  rw [amm]
  split
  · exact old
  · cases h : pool with
    | none => exact frame old rfl rfl (fun _ => rfl)
    | some o => exact executed (frame old rfl rfl (fun _ => rfl)) (mem o h)

theorem next (old : Source r c m os s) (x : Next) :
    Source r c m os (take s x) := frame old rfl rfl (fun _ => rfl)

theorem looped (old : Source r c m os s) (mem : ∀ x ∈ xs, ∀ o ∈ x.tip, o ∈ os) :
    Source r c m os (loop r c m s xs) := by
  induction xs generalizing s with
  | nil => exact old
  | cons x xs ih =>
    obtain ⟨inList,tail⟩ := List.forall_mem_cons.mp mem
    rw [loop]
    cases h : x.tip with
    | none => exact next old x
    | some o =>
      have live := executed (next old x) (inList o h)
      dsimp only
      split
      · exact ih live tail
      · exact live

theorem started {x : Next} (inList : ∀ o ∈ pool, o ∈ os)
    (mem : ∀ u ∈ x::xs, ∀ o ∈ u.tip, o ∈ os) :
    Source r c m os (start r c m x xs pool) := by
  obtain ⟨front,tail⟩ := List.forall_mem_cons.mp mem
  have init := next (empty r c m os) x
  rw [start]
  cases h : x.tip with
  | none => exact market init inList _
  | some o =>
    dsimp only
    split
    · exact market init inList _
    have live := market init inList (some o.quality)
    split
    · exact live
    have step := executed live (front o h)
    split
    · exact looped step tail
    · exact step

theorem run_source (r : Rules) (c : Context) (m : Math) (xs : List Next) (pool : Option Offer) :
    Source r c m (listed xs pool) (run r c m xs pool) := by
  have mem : ∀ o ∈ pool, o ∈ listed xs pool := by
    intro o h
    exact List.mem_append.mpr (.inl (by simp [h]))
  unfold run
  apply frame (z := finish _) _ rfl rfl (fun _ => rfl)
  cases xs with
  | nil =>
    apply started mem
    simp
  | cons x xs =>
    apply started mem
    exact fun u h o hit => List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨u,h,hit⟩))

theorem identified (hit : a ∈ (run r c m xs pool).calls) :
    ∃ o ∈ listed xs pool, a.key = o.key ∧
      (run r c m xs pool).current = some o.quality ∧ a.inRate = (charges c o).1 ∧
      a.outRate = (charges c o).2 ∧ allowed r c o = true ∧
      StepPolicy.checkQuality c.policy o.quality = true := by
  obtain ⟨o,mem,_,eligible,quality⟩ := (run_source r c m xs pool).2 a hit
  obtain ⟨key,i,g⟩ := (authorized eligible).2.2.2
  exact ⟨o,mem,key,quality,i,g,eligible.2.2.1,eligible.2.2.2.1⟩

end XRPL.BookStepTrace
