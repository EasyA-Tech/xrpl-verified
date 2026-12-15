import FlowOutcome
import FlowCleanupViews

/-! The chronological list of passes that actually enter cleanup. An
overflow before cleanup and an exhausted pass budget contribute no pass. -/
namespace XRPL.FlowCleanupTrace
open FlowEngine
open FlowRound (Config Context removed result)
open FlowCleanup (Query clean allowed before)

def passes (cfg : Config) (m : Observe) (f : Query) : Nat → State → List State
  | 0,_ => []
  | k+1,s =>
    let c := prepare cfg m s
    if running cfg.terms s && !overflow s c then
      s :: (if FlowRound.stop c then [] else passes cfg m f k (update f s c))
    else []

def check (cfg : Config) (s : State) := !s.saved.isEmpty && cfg.fix35

def view (cfg : Config) (m : Observe) (s : State) :=
  applyView s (selected (prepare cfg m s))

def atKey (cfg : Config) (m : Observe) (f : Query) (s : State) (n : Nat) :=
  before f (view cfg m s) (removed (prepare cfg m s)) n

def marked (cfg : Config) (m : Observe) (f : Query) (s : State) (n : Nat) : Prop :=
  n ∈ removed (prepare cfg m s) ∧ allowed f (check cfg s) (atKey cfg m f s n) n = true

variable {cfg : Config} {m : Observe} {f : Query} {s : State} {n k base : Nat} {slots : List Nat}

theorem update_mem :
    n ∈ (update f s (prepare cfg m s)).ledger.permanent ↔
    n ∈ s.ledger.permanent ∨ marked cfg m f s n := by
  unfold update
  simp only [FlowCleanup.clean_mem]
  rfl

theorem length :
    (loop cfg m f k s).state.passes = s.passes + (passes cfg m f k s).length := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [loop,passes]
    cases a : running cfg.terms s
    · simp
    cases b : overflow s (prepare cfg m s)
    · cases c : FlowRound.stop (prepare cfg m s)
      · simp only [a,b,c,Bool.not_false,Bool.and_self,if_true,Bool.false_eq_true,if_false,
          List.length_cons,ih]
        simp [update,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
      simp [a,b,c,update]
    simp [a,b]

theorem track :
    n ∈ (loop cfg m f k s).state.ledger.permanent ↔
    n ∈ s.ledger.permanent ∨ ∃ x ∈ passes cfg m f k s, marked cfg m f x n := by
  induction k generalizing s with
  | zero => simp [loop,passes]
  | succ k ih =>
    cases a : running cfg.terms s
    · simp [loop,passes,a]
    cases b : overflow s (prepare cfg m s)
    · cases c : FlowRound.stop (prepare cfg m s)
      · simp [loop,passes,a,b,c,ih,update_mem,or_assoc]
      simp [loop,passes,a,b,c,update_mem]
    simp [loop,passes,a,b]

theorem pass_live {x : State} (hit : x ∈ passes cfg m f k s) :
    running cfg.terms x = true ∧ overflow x (prepare cfg m x) = false ∧
    s.passes ≤ x.passes ∧ x.passes < s.passes+k := by
  induction k generalizing s with
  | zero => simp [passes] at hit
  | succ k ih =>
    rw [passes] at hit
    split at hit
    next gate =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at gate
      rcases List.mem_cons.mp hit with rfl | later
      · exact ⟨gate.1,gate.2,Nat.le_refl _,by omega⟩
      split at later
      · contradiction
      obtain ⟨a,b,d,e⟩ := ih later
      simp only [update] at d e
      exact ⟨a,b,by omega,by omega⟩
    contradiction

theorem source {c : Context} : n ∈ removed c ↔
    ∃ i ∈ (result c).visited, FlowRound.gate c i = true ∧ n ∈ (FlowRound.response c i).permanent := by
  simp [removed,FlowRound.answers,FlowRound.tried,and_assoc]
  constructor
  · rintro ⟨_,⟨i,h,g,rfl⟩,keep⟩
    exact ⟨i,h,g,keep⟩
  rintro ⟨i,h,g,keep⟩
  exact ⟨_,⟨i,h,g,rfl⟩,keep⟩

theorem contributor (h : marked cfg m f s n) :
    ∃ i ∈ s.next, i ∈ FlowRound.tried (prepare cfg m s) ∧
      n ∈ (FlowRound.response (prepare cfg m s) i).permanent := by
  let c := prepare cfg m s
  obtain ⟨i,visited,open',inside⟩ := source.mp h.1
  have tried : i ∈ FlowRound.tried c := List.mem_filter.mpr ⟨visited,open'⟩
  have active := (FlowPriority.attempted (c := c)).subset tried
  have input : c.active ⊆ s.next :=
    StrandSelect.subset (q := c.market.quality) (l := cfg.terms.limit)
  exact ⟨i,input active,tried,inside⟩

theorem origin : n ∈ (execute cfg m f base slots).state.ledger.permanent ↔
    ∃ x ∈ passes cfg m f 999 (initial base slots), marked cfg m f x n := by
  rw [execute,track]
  exact or_iff_right List.not_mem_nil

theorem published : n ∈ (FlowFinish.publish base (run cfg m f base slots)).removable ↔
    (run cfg m f base slots).code ≠ 0 ∧
    ∃ x ∈ passes cfg m f 999 (initial base slots), marked cfg m f x n := by
  by_cases h : (run cfg m f base slots).code = 0
  · rw [FlowOutcome.published h]
    simp [h]
  rw [(FlowOutcome.rollback h).2.1,origin,and_iff_right h]

theorem no_history (first : s.saved = []) :
    marked cfg m f s n ↔ n ∈ removed (prepare cfg m s) := by
  simp [marked,check,first,allowed]

theorem prior_view {model : FlowCleanupViews.Model} (saved : s.saved ≠ [])
    (fix : cfg.fix35 = true) (hit : n ∈ removed (prepare cfg m s)) :
    ¬ marked cfg m (FlowCleanupViews.query model) s n ↔
    ∃ e, model.offer n = some e ∧ StreamFilter.Live model.book e ∧
      FlowCleanupViews.reason model n (atKey cfg m (FlowCleanupViews.query model) s n) e := by
  simp [marked,hit,FlowCleanupViews.eligible,check,saved,fix]

end XRPL.FlowCleanupTrace
