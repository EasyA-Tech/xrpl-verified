import Progress
import RoundStall
import PauseRule

/-! Local Consensus::phaseEstablish transition. The transaction-set and
    dispute observations are supplied at the points where the caller reads
    them. See PhaseProgress.md for the adaptor and scheduling assumptions. -/
namespace XRPL.Establish
open Consensus (Round Decision checkConsensus)
open CloseVotes (Times Stage fresh choose)
open RoundStall (Dispute blocked)

structure History where
  previous : Nat
  previousMs : Nat

/-- The same input supplies proposal timestamps before pruning and
    transaction set equalities against the post-update local position. -/
structure Observation where
  ms : Nat
  times : Times
  lag : PauseRule.Input
  finished : Nat
  disputes : List Dispute := []
  changedBefore : Bool := false
  changedDuring : Bool := false

structure Receipt where
  decision : Decision
  storedProposers : Nat
  previousForNext : Nat
  elapsed : Nat
  proposing : Bool
  deriving DecidableEq

structure State where
  calls : Nat := 0
  quiet : Nat := 0
  level : Stage := .init
  proposing : Bool
  bowed : Bool := false
  accepted : Option Receipt := none

def initial (proposing : Bool) : State := {proposing}

def quietAfter (s : State) (o : Observation) : Nat :=
  if 1950 ≤ o.ms ∧ o.changedDuring then 0
  else (if o.changedBefore then 0 else s.quiet) + 1

def levelAfter (h : History) (s : State) (o : Observation) : Stage :=
  if o.ms < 1950 then s.level else
    CloseVotes.next o.times s.level (CloseVotes.progress o.ms h.previousMs)

def close (h : History) (s : State) (o : Observation) : Bool :=
  (choose o.times s.proposing (levelAfter h s o)).2

def peers (o : Observation) : Nat := (fresh o.times).length
def agreeing (o : Observation) : Nat := (fresh o.times).countP (·.matchesSet)

def round (h : History) (s : State) (o : Observation) : Round :=
  ⟨h.previous,peers o,agreeing o,o.finished,h.previousMs,o.ms,
    blocked (close h s o) s.proposing (quietAfter s o) o.disputes,s.proposing⟩

def decision (h : History) (s : State) (o : Observation) : Decision :=
  checkConsensus (round h s o)

inductive Signal where
  | warmup
  | paused
  | checked (d : Decision)
  deriving DecidableEq

def signal (h : History) (s : State) (o : Observation) : Signal :=
  if o.ms < 1950 then .warmup
  else if PauseRule.pause o.ms o.lag then .paused else .checked (decision h s o)

def minCalls : Nat := [Stage.init,.mid,.late,.stuck].length * 2

def gate (calls : Nat) : Signal → Bool
  | .warmup | .paused | .checked .no => false
  | .checked .expired => decide (minCalls ≤ calls)
  | .checked .yes | .checked .movedOn => true

def leaves (calls : Nat) : Signal → Bool
  | .checked .expired => decide (minCalls ≤ calls)
  | _ => false

def pass (h : History) (s : State) (o : Observation) :=
  gate (s.calls+1) (signal h s o) && close h s o

def leave (h : History) (s : State) (o : Observation) :=
  leaves (s.calls+1) (signal h s o)

def sendsBow (h : History) (s : State) (o : Observation) :=
  leave h s o && s.proposing && !s.bowed

def proposesAfter (h : History) (s : State) (o : Observation) :=
  s.proposing && !leave h s o

def receipt (h : History) (s : State) (o : Observation) : Receipt :=
  ⟨decision h s o, o.times.peers.length, peers o, o.ms, proposesAfter h s o⟩

/-- The phase test in timerEntry freezes an accepted round until restart. -/
def tick (h : History) (s : State) (o : Observation) : State :=
  if s.accepted.isSome then s else
  { calls := s.calls + 1
    quiet := quietAfter s o
    level := levelAfter h s o
    proposing := proposesAfter h s o
    bowed := s.bowed || sendsBow h s o
    accepted := if pass h s o then some (receipt h s o) else none }

theorem counts (o : Observation) :
    agreeing o ≤ peers o ∧ peers o ≤ o.times.peers.length :=
  ⟨List.countP_le_length,List.length_filter_le ..⟩

theorem stall_iff (h : History) (s : State) (o : Observation) :
    (round h s o).stalled = true ↔
      close h s o = true ∧ o.disputes ≠ [] ∧
      ∀ d ∈ o.disputes, RoundStall.Stuck d s.proposing (quietAfter s o) :=
  RoundStall.blocked_iff ..

theorem at_minimum (h : History) (s : State) (o : Observation) (edge : o.ms = 1950) :
    signal h s o = if PauseRule.pause o.ms o.lag then .paused else .checked .no := by
  simp [signal,decision,checkConsensus,round,edge]

theorem have_iff (calls : Nat) (d : Decision) :
    gate calls (.checked d) = true ↔ d ≠ .no ∧ (d = .expired → 8 ≤ calls) := by
  cases d <;> simp [gate,minCalls]

theorem pass_iff (h : History) (s : State) (o : Observation) :
    pass h s o = true ↔
    1950 ≤ o.ms ∧ PauseRule.pause o.ms o.lag = false ∧
    decision h s o ≠ .no ∧ (decision h s o = .expired → 8 ≤ s.calls + 1) ∧
    close h s o = true := by
  unfold pass signal
  split
  · rename_i early
    simp [gate,Nat.not_le.mpr early]
  rename_i late
  split
  · rename_i paused
    simp [gate,paused]
  rename_i go
  simp [have_iff,Nat.le_of_not_lt late,go,and_assoc]

theorem leave_iff (h : History) (s : State) (o : Observation) :
    leave h s o = true ↔ decision h s o = .expired ∧ 8 ≤ s.calls + 1 := by
  have eq : ∀ d : Decision, leaves (s.calls+1) (.checked d) = true ↔
      d = .expired ∧ 8 ≤ s.calls + 1 := by
    intro d
    cases d <;> simp [leaves,minCalls]
  have late : decision h s o = .expired → 15000 < o.ms :=
    fun exp => ((Consensus.expired_iff ..).mp exp).2.2.2.1
  by_cases time : 15000 < o.ms
  · simp [leave,signal,PauseRule.ends _ _ time,show ¬o.ms < 1950 by omega,eq]
  have no : decision h s o ≠ .expired := fun x => time (late x)
  unfold leave signal
  split
  · simp [leaves,no]
  split
  · simp [leaves,no]
  simp [eq,no]

theorem participation {h : History} {s : State} {o : Observation}
    (ok : pass h s o = true) :
    1950 < o.ms ∧ (h.previous*3/4 ≤ peers o ∨ h.previousMs + 1950 ≤ o.ms) := by
  have tested := ((pass_iff ..).mp ok).2.2.1
  unfold decision checkConsensus at tested
  by_cases early : o.ms ≤ 1950
  · exact (tested (if_pos early)).elim
  have block : ¬(peers o < h.previous*3/4 ∧ o.ms < h.previousMs + 1950) :=
    fun hold => tested ((if_neg early).trans (if_pos hold))
  omega

theorem paused_no_check {h : History} {s : State} {o : Observation}
    (hold : PauseRule.pause o.ms o.lag = true) :
    pass h s o = false ∧ leave h s o = false := by
  unfold pass leave signal
  split <;> simp [gate,leaves,hold]

theorem without_close {h : History} {s : State} {o : Observation}
    (no : close h s o = false) : pass h s o = false := by
  simp [pass,no]

theorem frozen {h : History} {s : State} {o : Observation}
    (done : s.accepted ≠ none) : tick h s o = s := by
  cases eq : s.accepted <;> simp_all [tick]

theorem calls_next {h : History} {s : State} {o : Observation}
    (live : s.accepted = none) : (tick h s o).calls = s.calls + 1 := by
  simp [tick,live]

theorem accepted_iff {h : History} {s : State} {o : Observation} {x : Receipt}
    (live : s.accepted = none) :
    (tick h s o).accepted = some x ↔ pass h s o = true ∧ x = receipt h s o := by
  cases ok : pass h s o <;> simp [tick,live,ok,eq_comm]

theorem delayed {h : History} {s : State} {o : Observation}
    (live : s.accepted = none) (expiry : decision h s o = .expired)
    (short : s.calls + 1 < 8) :
    leave h s o = false ∧ (tick h s o).accepted = none ∧
    (tick h s o).proposing = s.proposing := by
  have no : leave h s o = false := by
    apply Bool.eq_false_iff.mpr
    simp [leave_iff,expiry,Nat.not_le.mpr short]
  have fail : pass h s o = false := by
    apply Bool.eq_false_iff.mpr
    simp [pass_iff,expiry,Nat.not_le.mpr short]
  simp [tick,live,no,fail,proposesAfter]

theorem expired_transition {h : History} {s : State} {o : Observation}
    (live : s.accepted = none) (expiry : decision h s o = .expired)
    (enough : 8 ≤ s.calls + 1) :
    leave h s o = true ∧ (tick h s o).proposing = false ∧
    sendsBow h s o = (s.proposing && !s.bowed) ∧
    (tick h s o).accepted =
      if close h s o then some (receipt h s o) else none := by
  have yes := (leave_iff ..).mpr ⟨expiry,enough⟩
  have late : 15000 < o.ms := ((Consensus.expired_iff ..).mp expiry).2.2.2.1
  have same : pass h s o = close h s o := by
    simp [pass,signal,show ¬o.ms < 1950 by omega,PauseRule.ends _ _ late,expiry,gate,
      show minCalls ≤ s.calls+1 from enough]
  simp [tick,live,yes,same,proposesAfter,sendsBow]

theorem moved_on {h : History} {s : State} {o : Observation}
    (moved : decision h s o = .movedOn) :
    0 < peers o ∧ 4*peers o ≤ 5*o.finished ∧ leave h s o = false ∧
    (pass h s o = true ↔ PauseRule.pause o.ms o.lag = false ∧ close h s o = true) := by
  obtain ⟨ready,_,pos,enough⟩ := (Consensus.moved_on_iff ..).mp moved
  have late : 1950 < o.ms := ready.1
  refine ⟨pos,enough,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    simp [leave_iff,moved]
  simp [pass_iff,moved,Nat.le_of_lt late]

theorem stalled_yes {h : History} {s : State} {o : Observation}
    (go : PauseRule.pause o.ms o.lag = false) (peersPresent : 0 < peers o)
    (ready : Progress.readyTime (round h s o) ≤ o.ms)
    (stuck : (round h s o).stalled = true) :
    decision h s o = .yes ∧ pass h s o = true := by
  have r := (Progress.ready_iff _).mpr ready
  have yes : decision h s o = .yes :=
    (Consensus.yes_iff _).mpr ⟨r,Or.inr ⟨peersPresent,Or.inl stuck⟩⟩
  have late : 1950 < o.ms := r.1
  have ct := ((stall_iff ..).mp stuck).1
  exact ⟨yes,(pass_iff ..).mpr (by simp [Nat.le_of_lt late,go,yes,ct])⟩

theorem supported_yes {h : History} {s : State} {o : Observation}
    (go : PauseRule.pause o.ms o.lag = false) (peersPresent : 0 < peers o)
    (ready : Progress.readyTime (round h s o) ≤ o.ms)
    (support : 4*(peers o+s.proposing.toNat) ≤ 5*(agreeing o+s.proposing.toNat))
    (ct : close h s o = true) : decision h s o = .yes ∧ pass h s o = true := by
  have yes : decision h s o = .yes := Progress.supported_yes ready peersPresent support
  have late : 1950 < o.ms := ((Progress.ready_iff _).mpr ready).1
  exact ⟨yes,(pass_iff ..).mpr (by simp [Nat.le_of_lt late,go,yes,ct])⟩

theorem alone {h : History} {s : State} {o : Observation}
    (empty : fresh o.times = []) :
    pass h s o = true ↔ max (Progress.readyTime (round h s o)) 15001 ≤ o.ms := by
  have zero : (round h s o).total = 0 := by simp [round,peers,empty]
  have yes := Progress.alone_iff zero
  change decision h s o = .yes ↔ max (Progress.readyTime (round h s o)) 15001 ≤ o.ms at yes
  have ct : close h s o = true := (CloseVotes.close_iff ..).mpr (Or.inl empty)
  constructor
  · intro ok
    apply yes.mp
    have notNo := ((pass_iff ..).mp ok).2.2.1
    cases d : decision h s o with
    | yes => rfl
    | no => contradiction
    | movedOn =>
      have more := ((Consensus.moved_on_iff ..).mp d).2.2.1
      omega
    | expired =>
      have bad := (Consensus.expired_iff ..).mp d
      have past := bad.2.2.2.1
      have cond := bad.2.1
      simp [Consensus.currentReached,Consensus.checkReached,zero,past] at cond
  intro time
  have late : 15000 < o.ms := by omega
  simp [pass_iff,yes.mpr time,ct,PauseRule.ends _ _ late,show 1950 ≤ o.ms by omega]

/-- At the helper deadline and with enough Establish calls, close time
    is the only remaining test. No stability assumption on peer counts. -/
theorem late_iff {h : History} {s : State} {o : Observation}
    (time : Progress.decisionTime h.previousMs ≤ o.ms) (count : 8 ≤ s.calls + 1) :
    pass h s o = true ↔ close h s o = true := by
  have notNo : decision h s o ≠ .no := Progress.decision_deadline time
  have late : 15000 < o.ms := by unfold Progress.decisionTime at time; omega
  simp [pass_iff,notNo,count,PauseRule.ends _ _ late,show 1950 ≤ o.ms by omega]

/-- The earlier participation guard can be discharged by observing enough
    peers instead of waiting another previous-round interval. -/
def expiryTime (prev : Nat) := min (max (10 * prev) 15000) 120000 + 1

theorem late_with_participation {h : History} {s : State} {o : Observation}
    (time : expiryTime h.previousMs ≤ o.ms) (count : 8 ≤ s.calls+1)
    (part : h.previous*3/4 ≤ peers o) :
    pass h s o = true ↔ close h s o = true := by
  unfold expiryTime at time
  have late : 15000 < o.ms := by omega
  have expiry : o.ms > min (max (h.previousMs * 10) 15000) 120000 := by omega
  have no : decision h s o ≠ .no := by
    simp only [decision,checkConsensus,round,show ¬o.ms ≤ 1950 by omega,if_false,
      Nat.not_lt.mpr part,false_and,expiry,if_true]
    split <;> simp
    split <;> simp
  simp [pass_iff,no,count,PauseRule.ends _ _ late,show 1950 ≤ o.ms by omega]

theorem disconnect_bound {h : History} {s : State} {o : Observation}
    (empty : fresh o.times = []) (time : max 15001 (h.previousMs + 1950) ≤ o.ms) :
    decision h s o = .yes ∧ pass h s o = true := by
  have zero : (round h s o).total = 0 := by simp [round,peers,empty]
  have long : max (Progress.readyTime (round h s o)) 15001 ≤ o.ms := by
    simp only [Progress.readyTime,round]
    split <;> omega
  exact ⟨(Progress.alone_iff zero).mpr long,(alone empty).mpr long⟩

theorem next_high {h : History} {s : State} {o : Observation}
    (live : s.accepted = none)
    (long : 2 * max h.previousMs 5000 ≤ o.ms) (present : fresh o.times ≠ []) :
    (tick h s o).level = CloseVotes.nextStage s.level := by
  have high : 200 ≤ CloseVotes.progress o.ms h.previousMs :=
    (CloseVotes.progress_iff ..).mpr (by omega)
  simp [tick,live,levelAfter,show ¬o.ms < 1950 by omega,CloseVotes.high_close_step _ _ _ high present]

/-- These are conditions for reaching the validate call in doAccept.
    Building, compatibility, sequence eligibility and the initial validation
    option all belong to the adaptor. -/
def callsValidate (x : Receipt) (built validating compatible seqOK : Bool) :=
  built && validating && compatible && x.decision != .movedOn && seqOK

theorem validation_gate (x : Receipt) (built validating compatible seqOK : Bool) :
    callsValidate x built validating compatible seqOK = true ↔
    built = true ∧ validating = true ∧ compatible = true ∧
    x.decision ≠ .movedOn ∧ seqOK = true := by
  simp [callsValidate,and_assoc]

theorem expiry_gate (x : Receipt) (expiry : x.decision = .expired) :
    callsValidate x true true true true = true := by
  simp [callsValidate,expiry]

end XRPL.Establish
