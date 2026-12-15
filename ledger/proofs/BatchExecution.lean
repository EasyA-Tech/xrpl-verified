import CommonStages

/-! Transaction classification and the nested OpenView loop in apply.cpp.
    Each call can return an arbitrary staged view, code and applied bit.
    The ordinary return path is modeled without C++ exceptions. -/
namespace XRPL.BatchExecution

inductive Mode where
  | atomic | onlyOne | untilFailure | independent
  deriving BEq, DecidableEq, Repr

def fromBits : Bool → Bool → Bool → Bool → Option Mode
  | true,false,false,false => some .atomic
  | false,true,false,false => some .onlyOne
  | false,false,true,false => some .untilFailure
  | false,false,false,true => some .independent
  | _,_,_,_ => none

def mode (flags : Nat) :=
  fromBits (flags.testBit 16) (flags.testBit 17) (flags.testBit 18) (flags.testBit 19)

theorem one_bit (flags : Nat) :
    (mode flags).isSome = true ↔
    ([16,17,18,19].filter (flags.testBit ·)).length = 1 := by
  unfold mode
  cases h : flags.testBit 16 <;> cases i : flags.testBit 17 <;>
    cases j : flags.testBit 18 <;> cases k : flags.testBit 19 <;> simp [h,i,j,k,fromBits]

theorem bits :
    mode 0x10000 = some .atomic ∧ mode 0x20000 = some .onlyOne ∧
    mode 0x40000 = some .untilFailure ∧ mode 0x80000 = some .independent := by decide

inductive Verdict where
  | success | fail | retry
  deriving BEq, DecidableEq, Repr

structure Event where
  code : Int
  applied : Bool
  deriving DecidableEq, Repr

def verdict (e : Event) : Verdict :=
  if e.applied then .success
  else if -199 ≤ e.code ∧ e.code < -99 ∨ -299 ≤ e.code ∧ e.code < -199 ∨
      -399 ≤ e.code ∧ e.code < -299 then .fail
  else .retry

def tes (e : Event) := e.code == 0
def accepted (e : Event) := tes e || decide (100 ≤ e.code)
def keep (e : Event) := e.applied && accepted e
def coherent (e : Event) := e.applied = accepted e

theorem verdict_fail (e : Event) :
    verdict e = .fail ↔ e.applied = false ∧ -399 ≤ e.code ∧ e.code < -99 := by
  cases h : e.applied <;> simp [verdict,h,CommonStages.ite_eq_iff] <;> omega

theorem verdict_retry (e : Event) :
    verdict e = .retry ↔ e.applied = false ∧ (e.code < -399 ∨ -99 ≤ e.code) := by
  cases h : e.applied <;> simp [verdict,h,CommonStages.ite_eq_iff] <;> omega

theorem verdict_success (e : Event) : verdict e = .success ↔ e.applied = true := by
  cases h : e.applied <;> simp [verdict,h,CommonStages.ite_eq_iff]

def aborts (m : Mode) (e : Event) := !tes e && decide (m = .atomic)

def stops (m : Mode) (e : Event) :=
  if !tes e then decide (m = .atomic) || decide (m = .untilFailure) else decide (m = .onlyOne)

structure Step (σ : Type) where
  event : Event
  after : σ

structure Run (σ : Type) where
  events : List Event
  staged : σ
  count : Nat
  rollback : Bool

variable {σ α : Type}
abbrev Engine (σ α : Type) := σ → α → Step σ

def advance (s : σ) (x : Step σ) : σ := if keep x.event then x.after else s

def empty (s : σ) : Run σ := ⟨[],s,0,false⟩

def prepend (e : Event) (r : Run σ) : Run σ :=
  {r with events := e :: r.events, count := e.applied.toNat + r.count}

def run (m : Mode) (step : Engine σ α) (s : σ) : List α → Run σ
  | [] => empty s
  | x :: xs =>
    let r := step s x
    let next := advance s r
    if stops m r.event then
      ⟨[r.event],next,r.event.applied.toNat,aborts m r.event⟩
    else prepend r.event (run m step next xs)

def merge (r : Run σ) := !r.rollback && r.count != 0

def commit (s : σ) (r : Run σ) := if merge r then r.staged else s

def outer (step : Engine σ α) (m : Mode) (s : σ) (isBatch : Bool)
    (applied : Step σ) (xs : List α) : Verdict × σ :=
  if applied.event.applied then
    if tes applied.event && isBatch then
      (.success,commit applied.after (run m step applied.after xs))
    else (.success,applied.after)
  else (verdict applied.event,s)

def traceAll (step : Engine σ α) (s : σ) : List α → List Event
  | [] => []
  | x :: xs => (step s x).event :: traceAll step (advance s (step s x)) xs

def through (predicate : Event → Bool) : List Event → List Event
  | [] => []
  | e :: es => if predicate e then [e] else e :: through predicate es

variable (m : Mode) (step : Engine σ α) (s : σ) (xs : List α)

theorem trace_length : (traceAll step s xs).length = xs.length := by
  induction xs generalizing s <;> simp_all [traceAll]

theorem exact_trace : (run m step s xs).events = through (stops m) (traceAll step s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run,traceAll,through]
    split <;> simp [prepend,ih]

theorem through_prefix (p : Event → Bool) (es : List Event) : through p es <+: es := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [through]
    split
    · exact ⟨xs,rfl⟩
    obtain ⟨tail,h⟩ := ih
    exact ⟨tail,by simp [h]⟩

theorem length_bound : (run m step s xs).events.length ≤ xs.length := by
  rw [exact_trace,← trace_length step s xs]
  exact (through_prefix ..).length_le

theorem counts : (run m step s xs).count = ((run m step s xs).events.filter Event.applied).length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run]
    split <;> cases h : (step s x).event.applied <;> simp [prepend,h,ih,Nat.add_comm]

theorem rollback_exact :
    (run m step s xs).rollback = (decide (m = .atomic) && !(traceAll step s xs).all tes) := by
  induction xs generalizing s with
  | nil => simp [run,empty,traceAll]
  | cons x xs ih =>
    simp only [run,traceAll]
    cases m <;> cases val : tes (step s x).event <;>
      simp [stops,aborts,prepend,val,ih]

theorem merge_iff : merge (run m step s xs) = true ↔
    (m = .atomic → ∀ e ∈ traceAll step s xs, e.code = 0) ∧
    ∃ e ∈ through (stops m) (traceAll step s xs), e.applied = true := by
  rw [merge,rollback_exact,counts,exact_trace]
  simp [tes,List.filter_eq_nil_iff,List.all_eq_true]
  cases m <;> simp

theorem atomic_failure (bad : ∃ e ∈ traceAll step s xs, e.code ≠ 0) :
    commit s (run .atomic step s xs) = s ∧
    outer step .atomic s true ⟨⟨0,true⟩,s⟩ xs = (.success,s) := by
  have no : merge (run .atomic step s xs) ≠ true := by
    obtain ⟨e,inside,failed⟩ := bad
    exact fun ok => failed ((merge_iff ..).mp ok |>.1 rfl e inside)
  simp [outer,tes,commit,no]

theorem all_steps : (run .independent step s xs).events = traceAll step s xs := by
  rw [exact_trace]
  generalize traceAll step s xs = es
  induction es with
  | nil => rfl
  | cons e es ih => cases h : tes e <;> simp [through,stops,h,ih]

theorem until_failure : (run .untilFailure step s xs).events =
    through (fun e => !tes e) (traceAll step s xs) := by
  rw [exact_trace]
  have out : stops .untilFailure = fun e => !tes e := by
    funext e
    cases h : tes e <;> simp [stops,h]
  rw [out]

theorem only : (run .onlyOne step s xs).events =
    through tes (traceAll step s xs) := by
  rw [exact_trace]
  have out : stops .onlyOne = tes := by
    funext e
    cases h : tes e <;> simp [stops,h]
  rw [out]

theorem applied_event {e : Event} (ok : coherent e) : keep e = e.applied := by
  unfold coherent at ok
  simp [keep,ok]

theorem classify_outer (isBatch : Bool) (out : Step σ) :
    (outer step m s isBatch out xs).1 = verdict out.event := by
  cases h : out.event.applied <;> cases isBatch <;> cases k : tes out.event <;>
    simp [outer,verdict,h,k]

theorem keep_outer (before : σ) (code : Int) (bad : code ≠ 0) :
    outer step m before true ⟨⟨code,true⟩,s⟩ xs = (.success,s) := by
  simp [outer,tes,bad]

def iterate (step : Engine σ α) (s : σ) (x : α) : σ := advance s (step s x)

theorem exact_staging : (run m step s xs).staged =
    (xs.take (run m step s xs).events.length).foldl (iterate step) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run]
    split
    · rfl
    simp only [prepend,List.length_cons,List.take_succ_cons,List.foldl_cons,iterate]
    exact ih _

theorem no_applied (zero : (run m step s xs).count = 0) :
    (run m step s xs).staged = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run] at zero ⊢
    split
    · rename_i h
      rw [if_pos h] at zero
      cases eq : (step s x).event.applied <;> simp [eq] at zero <;> simp [advance,keep,eq]
    rename_i h
    rw [if_neg h] at zero
    cases eq : (step s x).event.applied <;> simp [prepend,eq] at zero
    rw [show advance s (step s x) = s by simp [advance,keep,eq]]
    exact ih s (by simpa [advance,keep,eq] using zero)

theorem no_rollback (ok : (run m step s xs).rollback = false) :
    commit s (run m step s xs) = (run m step s xs).staged := by
  by_cases h : (run m step s xs).count = 0
  · simp [commit,no_applied m step s xs h]
  simp [commit,merge,ok,h]

theorem all_or_nothing :
    commit s (run .atomic step s xs) =
      if (traceAll step s xs).all tes then xs.foldl (iterate step) s else s := by
  cases h : (traceAll step s xs).all tes with
  | false =>
    have bad : ∃ e ∈ traceAll step s xs, e.code ≠ 0 := by simpa [tes] using h
    exact (atomic_failure step s xs bad).1
  | true =>
    rw [no_rollback .atomic step s xs (by simp [rollback_exact,h]),exact_staging,exact_trace]
    have all : ∀ es, List.all es tes = true → through (stops .atomic) es = es := by
      intro es ok
      induction es with
      | nil => rfl
      | cons e es ih =>
        rw [List.all_cons,Bool.and_eq_true] at ok
        simp [through,stops,ok.1,ih ok.2]
    rw [all _ h,trace_length,List.take_length]
    rfl

theorem partial_commit (other : m ≠ .atomic) :
    commit s (run m step s xs) =
      (xs.take (through (stops m) (traceAll step s xs)).length).foldl (iterate step) s := by
  rw [no_rollback m step s xs (by simp [rollback_exact,other]),exact_staging,exact_trace]

theorem preserve (inv : σ → Prop) (start : inv s)
    (transition : ∀ u x, inv u → keep (step u x).event = true → inv (step u x).after) :
    inv (commit s (run m step s xs)) := by
  rw [commit]
  split
  · rw [exact_staging]
    rename_i h
    clear h
    generalize xs.take _ = ys
    induction ys generalizing s with
    | nil => exact start
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply ih
      unfold iterate advance
      split
      · exact transition _ _ start (by assumption)
      exact start
  exact start

def trial (s : Nat) (code : Int) : Step Nat :=
  let e : Event := ⟨code,decide (code = 0 ∨ 100 ≤ code)⟩
  ⟨e,10*s + (if code = 0 then 1 else 2)⟩

theorem exact_modes :
    let xs : List Int := [104,-99,0,139,0]
    outer trial .atomic 7 true ⟨⟨0,true⟩,8⟩ xs = (.success,8) ∧
    outer trial .untilFailure 7 true ⟨⟨0,true⟩,8⟩ xs = (.success,82) ∧
    outer trial .onlyOne 7 true ⟨⟨0,true⟩,8⟩ xs = (.success,821) ∧
    outer trial .independent 7 true ⟨⟨0,true⟩,8⟩ xs = (.success,82121) := by decide

theorem until_claim (x : α) (charged : 100 ≤ (step s x).event.code)
    (applied : (step s x).event.applied = true) :
    commit s (run .untilFailure step s (x::xs)) = (step s x).after := by
  have nonzero : (step s x).event.code ≠ 0 := by omega
  simp [run,commit,merge,aborts,stops,tes,nonzero,advance,keep,applied,accepted,charged]

theorem all_claims_only (claims : ∀ e ∈ traceAll step s xs, 100 ≤ e.code) :
    commit s (run .onlyOne step s xs) = xs.foldl (iterate step) s := by
  rw [no_rollback .onlyOne step s xs (by simp [rollback_exact]),exact_staging,only]
  have all : ∀ es, (∀ e ∈ es, 100 ≤ e.code) → through tes es = es := by
    intro es ok
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.forall_mem_cons] at ok
      have nz : e.code ≠ 0 := by omega
      simp [through,tes,nz,ih ok.2]
  rw [all _ claims,trace_length,List.take_length]

end XRPL.BatchExecution
