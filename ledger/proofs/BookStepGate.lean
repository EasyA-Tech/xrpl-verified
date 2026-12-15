import BookStepLimits

/-! Exact callback eligibility, overflow policy and early removal. -/
namespace XRPL.BookStepGate
open BookStep
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)

inductive Move
  | stop
  | drop (force : Bool)
  | overflow
  | enter (a : Call)
  deriving DecidableEq, Repr

def here (s : State) (o : Offer) :=
  if s.current.isNone then select s o else s

def move (r : Rules) (c : Context) (m : Math) (s : State) (o : Offer) : Move :=
  if s.current.isSome && s.current != some o.quality then .stop else
  if StepPolicy.selfCross c.policy o.owner o.quality then .drop true else
  if !allowed r c o then .drop true else
  if !StepPolicy.checkQuality c.policy o.quality then .stop else
  match prepare r c m o with
  | none => .overflow
  | some .stop => .stop
  | some (.remove force) => .drop force
  | some (.offer a) =>
    if blocked r c (here s o) then .stop else .enter a

def perform (r : Rules) (s : State) (o : Offer) : Move → Step
  | .stop => ⟨s,false⟩
  | .drop force => remove s o force
  | .overflow => exception r s o false
  | .enter a => callback r s o a

def Eligible (r : Rules) (c : Context) (m : Math) (s : State) (o : Offer) (a : Call) :=
  (s.current = none ∨ s.current = some o.quality) ∧
  StepPolicy.selfCross c.policy o.owner o.quality = false ∧
  allowed r c o = true ∧ StepPolicy.checkQuality c.policy o.quality = true ∧
  prepare r c m o = some (.offer a) ∧ blocked r c (here s o) = false

variable {r : Rules} {c : Context} {m : Math} {o : Offer} {s : State} {a : Call}

theorem split_action (r : Rules) (c : Context) (m : Math) (s : State) (o : Offer) :
    execute r c m s o = perform r (here s o) o (move r c m s o) := by
  cases h : s.current with
  | none =>
    simp [execute,h,here,move,process]
    (repeat' split) <;> simp_all [perform]
  | some q =>
    by_cases same : q = o.quality
    · simp [execute,h,here,move,process,same]
      (repeat' split) <;> simp_all [perform]
    · simp [execute,h,here,move,perform,same]

theorem moved : move r c m s o = .enter a ↔ Eligible r c m s o a := by
  have clear : (s.current.isSome && s.current != some o.quality) = false ↔
      s.current = none ∨ s.current = some o.quality := by
    cases s.current <;> simp
  rw [Eligible,← clear]
  unfold move
  (repeat' split) <;> simp_all [-Bool.and_eq_true,eq_comm (a := a)]

theorem call_iff : (execute r c m s o).state.calls = s.calls ++ [a] ↔ Eligible r c m s o a := by
  have same : (here s o).calls = s.calls := by unfold here;split <;> rfl
  rw [split_action,← moved]
  cases h : move r c m s o with
  | stop => simp [perform,same]
  | drop p => simp [perform,remove,same]
  | overflow => simp [perform,exception];split <;> simp [remove,same]
  | enter z =>
    cases k : o.callback with
    | some b => simp [perform,callback,k,same]
    | none => simp [perform,callback,k,exception];split <;> simp [remove,same]

theorem callback_iff : s.calls ≠ (execute r c m s o).state.calls ↔
    ∃ a, Eligible r c m s o a := by
  have same : (here s o).calls = s.calls := by unfold here;split <;> rfl
  simp only [← moved,split_action]
  cases h : move r c m s o with
  | stop => simp [perform,same]
  | drop p => simp [perform,remove,same]
  | overflow => simp [perform,exception];split <;> simp [remove,same]
  | enter z =>
    cases k : o.callback with
    | some b => simp [perform,callback,k,same]
    | none => simp [perform,callback,k,exception];split <;> simp [remove,same]

theorem authorized (pass : Eligible r c m s o a) :
    (if enabled r featureMPTokensV2.id then o.auth else o.cancelAuth) = 0 ∧
    StepPolicy.checkMPTDEX c.policy c.book o.owner o.checks = true ∧
    (c.policy.crossing = true → c.policy.defaultPath = true →
      o.quality ≤ c.policy.limit ∧ (o.owner ≠ c.policy.src ∨ o.owner ≠ c.policy.dst)) ∧
    BookStepLimits.Source o (charges c o).1 (charges c o).2 a := by
  obtain ⟨_,self,can,threshold,done,_⟩ := pass
  simp only [allowed,Bool.and_eq_true,beq_iff_eq] at can
  refine ⟨can.1,can.2,?_,BookStepLimits.prepared done⟩
  intro crossing direct
  have price : o.quality ≤ c.policy.limit := by
    simpa [StepPolicy.quality_iff,crossing,direct] using threshold
  refine ⟨price,?_⟩
  by_cases first : o.owner = c.policy.src
  · right;intro second
    have yes := (StepPolicy.self_iff (p := c.policy) (owner := o.owner) (q := o.quality)).mpr
      ⟨crossing,direct,price,first.symm,second.symm⟩
    rw [self] at yes;contradiction
  · exact .inl first

theorem pre_exception :
    (exception r s o false).more = true ↔
      enabled r featureMPTokensV2.id = true ∨ enabled r fixCleanup3_5_0.id = true := by
  simp [exception]
  split <;> simp_all [remove]

theorem post_exception :
    (exception r s o true).more = true ↔ enabled r featureMPTokensV2.id = true := by
  simp [exception]
  split <;> simp_all [remove]

theorem paused (early : s.attempted = false) (force : Bool) :
    (remove s o force).state.current = none := by simp [remove,early]

theorem fixed (late : s.attempted = true) (force : Bool) :
    (remove s o force).state.current = s.current := by simp [remove,late]

theorem same_quality (pass : Eligible r c m s o a)
    (multi : ranked r c = true) (dirty : s.permanent ≠ []) :
    (here s o).current = (here s o).ranked := by
  have same : (here s o).permanent = s.permanent := by unfold here;split <;> rfl
  have ok := pass.2.2.2.2.2
  simp [blocked,multi,same,dirty] at ok
  exact ok

end XRPL.BookStepGate
