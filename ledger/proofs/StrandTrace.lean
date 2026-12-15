import StrandResult

/-! Retries replace the same step cache, including its offer count. Removals
    accumulate across resets. Debug rechecks use a private removal set. -/
namespace XRPL.StrandTrace
open Strand

def patch (f : Observe) (steps : List Cache) (q : Request) :=
  steps.set q.index (f q).cache

def drops (f : Observe) (q : Request) :=
  if q.dir = .valid then [] else (f q).permanent

def Record (f : Observe) (xs : List Cache) (s : State) :=
  s.steps = s.trace.foldl (patch f) xs ∧ s.steps.length = xs.length ∧
  s.permanent = s.trace.flatMap (drops f) ∧
  s.trace.map Request.serial = List.range s.trace.length ∧
  ∀ q ∈ s.trace, q.index < xs.length ∧
    ∃ before after, s.trace = before ++ q::after ∧
      q.serial = before.length ∧ q.prior = (before.foldl (patch f) xs)[q.index]?.getD {}

variable {cfg : Config} {xs : List Cache} {s z : State} {f : Observe}
  {i n amount : Nat} {maximum : Option Nat}

theorem start (f : Observe) (cfg : Config) (xs : List Cache) : Record f xs (init cfg xs) := by
  simp [Record,init]

theorem unchanged (h : Record f xs s) (cache : z.steps = s.steps)
    (trace : z.trace = s.trace) (keys : z.permanent = s.permanent) : Record f xs z := by
  rw [Record,cache,trace,keys];exact h

theorem record (h : Record f xs s) (ok : i < xs.length) (d : Dir) (n : Nat) :
    Record f xs (invoke f s i d n) := by
  let req := ask s i d n
  simp only [Record,invoke,List.foldl_append,List.foldl_cons,List.foldl_nil,
    List.length_set,List.flatMap_append,List.flatMap_singleton,List.map_append,
    List.map_singleton,List.length_append,List.length_singleton,List.range_succ,List.forall_mem_append,
    List.forall_mem_singleton]
  refine ⟨?_,h.2.1,?_,?_,?_,?_⟩
  · rw [← h.1];rfl
  · rw [← h.2.2.1]
    cases d <;> simp [drops,ask]
  · rw [h.2.2.2.1];rfl
  · intro q mem
    obtain ⟨index,before,after,eq,serial,prior⟩ := h.2.2.2.2 q mem
    exact ⟨index,before,after ++ [req],by rw [eq,List.append_assoc,List.cons_append],
      serial,prior⟩
  · exact ⟨ok,s.trace,[],rfl,rfl,by rw [← h.1];rfl⟩

theorem require_keeps (h : Record f xs s) (dry mismatch : Failure) (ok : Bool) :
    Record f xs (require s dry mismatch ok) := by
  unfold require
  (repeat' split) <;> exact unchanged h rfl rfl rfl

theorem adjusted (h : Record f xs s) (ok : i < xs.length) (target : Nat) :
    Record f xs (adjust cfg f maximum s i target) := by
  unfold adjust
  split
  · exact h
  split
  · exact unchanged h rfl rfl rfl
  split
  · unfold inputLimit
    apply require_keeps
    exact unchanged (record (s:={s with sandbox := cfg.base}) (unchanged h rfl rfl rfl)
      (show 0 < xs.length by omega) .forward (maximum.getD 0)) rfl rfl rfl
  split
  · unfold retry
    apply require_keeps
    exact unchanged (record (s:={s with sandbox := cfg.base,funds := cfg.base})
      (unchanged h rfl rfl rfl) ok .reverse s.amount.get) rfl rfl rfl
  · exact h

theorem reverse (h : Record f xs s) (ok : n ≤ xs.length) :
    Record f xs (descend cfg f maximum n s amount) := by
  induction n generalizing s amount with
  | zero => exact h
  | succ n ih =>
    have step := adjusted (cfg:=cfg) (maximum:=maximum)
      (record h (show n < xs.length from ok) .reverse amount) ok amount
    rw [descend]
    split
    · exact step
    · exact ih step (by omega)

theorem forward (h : Record f xs s) (ok : i+n ≤ xs.length ∨ n = 0) :
    Record f xs (ascend f n s i amount) := by
  induction n generalizing s i amount with
  | zero => exact h
  | succ n ih =>
    have step : Record f xs (forwardStep f s i amount) :=
      require_keeps (record h (by omega : i < xs.length) .forward amount) _ _ _
    rw [ascend]
    split
    · exact step
    · exact ih step (by omega)

theorem checked (h : Record f xs s) (ok : i+n ≤ xs.length) :
    Record f xs (verify f n s i amount) := by
  induction n generalizing s i amount with
  | zero => exact h
  | succ n ih =>
    have step := record h (by omega : i < xs.length) .valid amount
    rw [verify]
    split
    · exact step
    · exact ih step (by omega)

theorem walked (cfg : Config) (xs : List Cache) (maximum : Option Nat) (amount : Nat) (f : Observe) :
    Record f xs (walk cfg xs maximum amount f) := by
  have h := start f cfg xs
  have rev := reverse (cfg:=cfg) (maximum:=maximum) (amount:=amount) h (Nat.le_refl _)
  simp only [walk]
  split
  · exact unchanged h rfl rfl rfl
  split
  · exact unchanged h rfl rfl rfl
  unfold resume
  split
  · exact rev
  split
  · exact rev
  · exact forward rev (by omega)

theorem checked_state (h : Record f xs s) : Record f xs (debug cfg f s amount) := by
  rw [debug]
  split
  · have base : Record f xs {s with sandbox:=cfg.base,funds:=cfg.base} := unchanged h rfl rfl rfl
    exact unchanged (checked (i:=0) (n:=s.steps.length) (amount:=amount) base
      (by simp [h.2.1])) rfl rfl rfl
  · exact h

def Report (f : Observe) (xs : List Cache) (r : Result) :=
  r.steps = r.trace.foldl (patch f) xs ∧ r.steps.length = xs.length ∧
  (∀ key, key ∈ r.permanent ↔ ∃ q ∈ r.trace, q.dir ≠ .valid ∧ key ∈ (f q).permanent) ∧
  r.trace.map Request.serial = List.range r.trace.length ∧
  ∀ q ∈ r.trace, q.index < xs.length ∧
    ∃ before after, r.trace = before ++ q::after ∧
      q.serial = before.length ∧ q.prior = (before.foldl (patch f) xs)[q.index]?.getD {}

theorem project (h : Record f xs s) (a : BookStep.Amounts) : Report f xs (result s a) := by
  refine ⟨h.1,h.2.1,?_,h.2.2.2.1,h.2.2.2.2⟩
  intro key
  simp only [result,BookStepMarket.unique,(List.mergeSort_perm _ _).mem_iff,
    StreamCleanup.dedup,h.2.2.1,List.mem_flatMap]
  apply exists_congr
  intro q
  by_cases debug : q.dir = .valid <;> simp [drops,debug]

theorem replay (cfg : Config) (xs : List Cache) (maximum : Option Nat) (amount : Nat)
    (f : Observe) : Report f xs (run cfg xs maximum amount f) := by
  have h := walked cfg xs maximum amount f
  rw [run,finish]
  split
  · exact project h _
  split
  · exact project (s:=(failed (walk cfg xs maximum amount f) .absentCache)) (unchanged h rfl rfl rfl) ⟨0,0⟩
  · exact project (checked_state h) _

end XRPL.StrandTrace
