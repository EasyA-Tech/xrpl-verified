import Establish
import PollWindow

/-! First exit from the open and establish phases, under conditional
    observations and bounded positive intervals while each phase lasts. -/
namespace XRPL.PhaseProgress
open Establish
open Progress (OpenLedger shouldCloseLedger decisionTime)
open PollWindow (Last Forces Schedule limit)

abbrev Inputs := Nat → Observation

structure Trace where
  history : History
  proposing : Bool
  obs : Inputs

/-- Observation zero is virtual. The first call consumes obs 1. -/
def run (r : Trace) : Nat → State
  | 0 => initial r.proposing
  | n+1 => tick r.history (run r n) (r.obs (n+1))

def pending (r : Trace) (n : Nat) : Prop := (run r n).accepted = none
def clock (r : Trace) (n : Nat) : Nat := (r.obs n).ms
def timed (r : Trace) (gap : Nat) : Prop :=
  clock r 0 = 0 ∧ 0 < gap ∧
  ∀ i, pending r i → clock r i < clock r (i+1) ∧ clock r (i+1) ≤ clock r i + gap

def stable (r : Trace) (fromMs : Nat) : Prop :=
  ∀ i, pending r i → fromMs ≤ clock r (i+1) →
  CloseVotes.Strong (r.obs (i+1)).times (run r i).proposing

def deadline (r : Trace) (fromMs : Nat) := max (decisionTime r.history.previousMs) fromMs
def bound (r : Trace) (fromMs gap : Nat) := limit (deadline r fromMs) 8 gap

variable {r : Trace} {i n g start : Nat}

theorem stays {x : Receipt} (accepted : (run r n).accepted = some x) (later : n ≤ i) :
    run r i = run r n := by
  induction i with
  | zero =>
    have h : n = 0 := by omega
    rw [h]
  | succ i ih =>
    by_cases eq : n = i + 1
    · rw [eq]
    rw [run,ih (by omega),frozen (by simp [accepted])]

theorem earlier (next : pending r (i+1)) : pending r i := by
  cases h : (run r i).accepted with
  | none => exact h
  | some x =>
    unfold pending at next
    rw [stays h (Nat.le_succ i),h] at next
    contradiction

theorem schedule (time : timed r g) : Schedule (pending r) (clock r) g :=
  ⟨rfl,time.1,time.2.1,fun _ => earlier,time.2.2⟩

theorem count (live : pending r i) : (run r i).calls = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := earlier live
    rw [run,calls_next prev,ih prev]

theorem exit_iff (live : pending r i) :
    ¬pending r (i+1) ↔ pass r.history (run r i) (r.obs (i+1)) = true := by
  unfold pending
  rw [run]
  change (run r i).accepted = none at live
  cases h : pass r.history (run r i) (r.obs (i+1)) <;> simp [tick,live,h]

theorem transition (last : Last (pending r) i) :
    let s := run r i
    let o := r.obs (i+1)
    let x := receipt r.history s o
    (run r (i+1)).accepted = some x ∧
    1950 < x.elapsed ∧ (r.history.previous*3/4 ≤ x.previousForNext ∨
      r.history.previousMs + 1950 ≤ x.elapsed) ∧
    x.previousForNext ≤ x.storedProposers ∧ x.decision ≠ .no ∧
    (x.decision = .expired → 8 ≤ i+1 ∧ x.proposing = false) ∧
    close r.history s o = true := by
  have ok := (exit_iff last.1).mp last.2
  obtain ⟨_,_,d,expired,closeOK⟩ := (pass_iff ..).mp ok
  obtain ⟨late,part⟩ := participation ok
  dsimp only
  refine ⟨(accepted_iff last.1).mpr ⟨ok,rfl⟩,late,part,(counts _).2,d,?_,closeOK⟩
  intro exp
  have n := expired exp
  have left := (leave_iff ..).mpr ⟨exp,n⟩
  rw [count last.1] at n
  exact ⟨n,by simp [receipt,proposesAfter,left]⟩

theorem after_deadline (live : pending r i) (enough : 8 ≤ i+1)
    (time : decisionTime r.history.previousMs ≤ clock r (i+1)) :
    ¬pending r (i+1) ↔
    let o := r.obs (i+1)
    let s := run r i
    CloseVotes.fresh o.times = [] ∨
      CloseVotes.Concentrated (CloseVotes.votes o.times s.proposing)
        (levelAfter r.history s o) := by
  rw [exit_iff live,late_iff time (by rw [count live]; exact enough)]
  exact CloseVotes.close_iff ..

theorem concentration_forces (agreement : stable r start) :
    Forces (pending r) (clock r) (deadline r start) 8 := by
  intro k live enough time
  have lag : decisionTime r.history.previousMs ≤ clock r (k+1) := Nat.le_trans (Nat.le_max_left _ _) time
  have settled : start ≤ clock r (k+1) := Nat.le_trans (Nat.le_max_right _ _) time
  rw [exit_iff live,late_iff lag (by rw [count live]; exact enough)]
  exact CloseVotes.strong_agrees _ (agreement k live settled)

theorem first_exit (time : timed r g) (agreement : stable r start) :
    ∃ i, Last (pending r) i ∧ i+1 ≤ max (deadline r start) 8 ∧
      clock r (i+1) < bound r start g :=
  PollWindow.completes (schedule time) (by decide : 0 < 8) (concentration_forces agreement)

theorem first_unique (time : timed r g) (a : Last (pending r) i) (b : Last (pending r) n) :
    i = n := PollWindow.unique (schedule time) a b

/-- Conversely, if no active call with an updated position has agreement
    on close time, there is no acceptance along this trace. -/
theorem no_time_no_exit
    (splitTimes : ∀ k, pending r k → 1950 ≤ clock r (k+1) →
      close r.history (run r k) (r.obs (k+1)) = false) (n : Nat) :
    pending r n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    by_cases next : pending r (k+1)
    · exact next
    have ok := (exit_iff ih).mp next
    obtain ⟨late,_,_,_,ct⟩ := (pass_iff ..).mp ok
    rw [splitTimes k ih late] at ct
    contradiction

def Supported (r : Trace) (start : Nat) : Prop :=
  ∀ k, pending r k → start ≤ clock r (k+1) →
    let s := run r k
    let o := r.obs (k+1)
    r.history.previous*3/4 ≤ peers o ∧ 0 < peers o ∧
    4*(peers o+s.proposing.toNat) ≤ 5*(agreeing o+s.proposing.toNat)

def Unpaused (r : Trace) (start : Nat) : Prop :=
  ∀ k, pending r k → start ≤ clock r (k+1) →
    PauseRule.pause (clock r (k+1)) (r.obs (k+1)).lag = false

theorem fast (live : pending r i) (agreement : stable r start)
    (support : Supported r start) (go : Unpaused r start)
    (time : max 1951 start ≤ clock r (i+1)) :
    decision r.history (run r i) (r.obs (i+1)) = .yes ∧ ¬pending r (i+1) := by
  have after : start ≤ clock r (i+1) := by omega
  obtain ⟨part,positive,votes⟩ := support i live after
  rw [exit_iff live]
  apply supported_yes (go i live after) positive _ votes
  · exact CloseVotes.strong_agrees _ (agreement i live after)
  · simp only [Progress.readyTime,round,part,if_true]
    exact Nat.le_trans (Nat.le_max_left _ _) time

theorem fast_exit (time : timed r g) (agreement : stable r start)
    (support : Supported r start) (go : Unpaused r start) :
    ∃ i, Last (pending r) i ∧ clock r (i+1) < max 1951 start + g ∧
      (clock r (i+1) < start ∨
        decision r.history (run r i) (r.obs (i+1)) = .yes) := by
  have force : Forces (pending r) (clock r) (max 1951 start) 1 :=
    fun _ live _ after => (fast live agreement support go after).2
  obtain ⟨k,last,_,finish⟩ := PollWindow.completes (schedule time) (by decide : 0 < 1) force
  simp only [limit,Nat.one_mul] at finish
  refine ⟨k,last,by omega,?_⟩
  by_cases early : clock r (k+1) < start
  · exact Or.inl early
  have late : 1950 < clock r (k+1) := (transition last).2.1
  exact Or.inr (fast last.1 agreement support go (by omega)).1

theorem fast_after_pause (time : timed r g) (agreement : stable r start)
    (support : Supported r start) :
    ∃ i, Last (pending r) i ∧ clock r (i+1) < max 15001 start + g := by
  have s : stable r (max 15001 start) :=
    fun k live after => agreement k live (Nat.le_trans (Nat.le_max_right _ _) after)
  have a : Supported r (max 15001 start) :=
    fun k live after => support k live (Nat.le_trans (Nat.le_max_right _ _) after)
  have go : Unpaused r (max 15001 start) :=
    fun k _ after => PauseRule.ends _ _ (Nat.le_trans (Nat.le_max_left _ _) after)
  obtain ⟨k,last,finish,_⟩ := fast_exit time s a go
  exact ⟨k,last,by omega⟩

theorem unanimous_exit (time : timed r g)
    (same : ∀ k, pending r k → start ≤ clock r (k+1) →
      ∃ t, ∀ x ∈ CloseVotes.votes (r.obs (k+1)).times (run r k).proposing, t = x) :
    ∃ i, Last (pending r) i ∧ clock r (i+1) < bound r start g := by
  have s : stable r start := fun k live after => CloseVotes.unanimous (same k live after)
  obtain ⟨k,last,_,finish⟩ := first_exit time s
  exact ⟨k,last,finish⟩

theorem bounded_previous (prev : r.history.previousMs ≤ 118051) (time : timed r g)
    (agreement : stable r start) (steady : start ≤ 120001) (small : g ≤ 15000) :
    ∃ i, Last (pending r) i ∧ clock r (i+1) < 120001 + g := by
  obtain ⟨k,last,_,finish⟩ := first_exit time agreement
  unfold bound limit deadline decisionTime at finish
  exact ⟨k,last,by omega⟩

def Participating (r : Trace) (start : Nat) : Prop :=
  ∀ k, pending r k → start ≤ clock r (k+1) →
    r.history.previous * 3 / 4 ≤ peers (r.obs (k+1))

theorem participation_exit (time : timed r g) (agreement : stable r start)
    (part : Participating r start) :
    ∃ i, Last (pending r) i ∧
      clock r (i+1) < limit (max (expiryTime r.history.previousMs) start) 8 g := by
  have force : Forces (pending r) (clock r) (max (expiryTime r.history.previousMs) start) 8 := by
    intro k live enough time
    have a : start ≤ clock r (k+1) := by omega
    have long : expiryTime r.history.previousMs ≤ (r.obs (k+1)).ms := by
      change _ ≤ clock r (k+1)
      omega
    rw [exit_iff live,late_with_participation long (by rw [count live];exact enough) (part k live a)]
    exact CloseVotes.strong_agrees _ (agreement k live a)
  obtain ⟨j,last,_,finish⟩ := PollWindow.completes (schedule time) (by decide : 0 < 8) force
  exact ⟨j,last,finish⟩

/-- Once every observed peer time is older than the cutoff or equal to
    it, only the ordinary minimum time and the participation hold remain. -/
def silent (r : Trace) (start : Nat) : Prop :=
  ∀ k, pending r k → start ≤ clock r (k+1) →
    let v := (r.obs (k+1)).times
    20 ≤ v.now ∧ ∀ p ∈ v.peers, p.seen + 20 ≤ v.now

theorem silent_exit (time : timed r g) (quiet : silent r start) :
    ∃ i, Last (pending r) i ∧
      clock r (i+1) < max start (max 15001 (r.history.previousMs + 1950)) + g := by
  have force : Forces (pending r) (clock r)
      (max start (max 15001 (r.history.previousMs + 1950))) 1 := by
    intro k live _ after
    obtain ⟨clockOK,stale⟩ := quiet k live (by omega)
    have alone := (CloseVotes.no_fresh_iff _ clockOK).mpr stale
    apply (exit_iff live).mpr
    apply (disconnect_bound alone _).2
    change _ ≤ clock r (k+1)
    omega
  obtain ⟨j,last,_,finish⟩ := PollWindow.completes (schedule time) (by decide : 0 < 1) force
  simp only [limit,Nat.one_mul] at finish
  exact ⟨j,last,by omega⟩

def highUpdate (r : Trace) (k : Nat) : Prop :=
  2 * max r.history.previousMs 5000 ≤ clock r (k+1) ∧
  CloseVotes.fresh (r.obs (k+1)).times ≠ []

theorem high_level (live : pending r i) (high : highUpdate r i) :
    (run r (i+1)).level = CloseVotes.nextStage (run r i).level := by
  rw [run]
  exact next_high live high.1 high.2

theorem third_high (live : pending r (i+2)) (first : highUpdate r i)
    (second : highUpdate r (i+1)) (third : highUpdate r (i+2)) :
    (run r (i+3)).level = .stuck := by
  have one := earlier live
  have zero := earlier one
  rw [high_level live third,high_level one second,high_level zero first]
  exact CloseVotes.three_updates _

theorem final_threshold (live : pending r (i+2)) (first : highUpdate r i)
    (second : highUpdate r (i+1)) (third : highUpdate r (i+2)) :
    let s := run r (i+2)
    let o := r.obs (i+3)
    close r.history s o = true ↔ CloseVotes.Strong o.times s.proposing := by
  have final := third_high live first second third
  have inPhase := live
  unfold pending at inPhase
  rw [run,tick,if_neg (by simp [inPhase])] at final
  change levelAfter r.history (run r (i+2)) (r.obs (i+3)) = .stuck at final
  dsimp only
  constructor
  · intro agree
    rw [close,final,CloseVotes.close_iff] at agree
    rcases agree with noPeers|⟨t,_,threshold,_⟩
    · exact Or.inl noPeers
    exact Or.inr ⟨t,threshold⟩
  exact CloseVotes.strong_agrees _

/-- Open-phase sampling has its own clock. Only live open checks need
    to meet the resolution and lag assumptions. -/
abbrev OpenInputs := Nat → OpenLedger

def opened (o : OpenInputs) : Nat → Prop
  | 0 => True
  | k+1 => opened o k ∧ shouldCloseLedger (o (k+1)) = false

def openClock (o : OpenInputs) (k : Nat) := (o k).openMs
def openBound (lag : Nat) := max 300000 (240000 + lag)

structure Opening (o : OpenInputs) (gap lag : Nat) : Prop where
  zero : openClock o 0 = 0
  positive : 0 < gap
  polls : ∀ k, opened o k →
    openClock o k < openClock o (k+1) ∧ openClock o (k+1) ≤ openClock o k + gap
  resolution : ∀ k, opened o k → (o (k+1)).resolutionSec ≤ 120
  offset : ∀ k, opened o k → (openClock o (k+1) : Int) ≤ (o (k+1)).sinceMs + lag

theorem open_exit {o : OpenInputs} {gap lag : Nat} (ok : Opening o gap lag) :
    ∃ k, Last (opened o) k ∧ shouldCloseLedger (o (k+1)) = true ∧
      openClock o (k+1) < openBound lag + gap := by
  have sch : Schedule (opened o) (openClock o) gap :=
    ⟨trivial,ok.zero,ok.positive,fun _ h => h.1,ok.polls⟩
  have force : Forces (opened o) (openClock o) (openBound lag) 1 := by
    intro k live _ after next
    have yes := Progress.close_deadline (ok.resolution k live) (ok.offset k live) after
    exact Bool.false_ne_true (next.2.symm.trans yes)
  obtain ⟨k,last,_,finish⟩ := PollWindow.completes sch (by decide : 0 < 1) force
  have yes : shouldCloseLedger (o (k+1)) = true := by
    cases h : shouldCloseLedger (o (k+1)) with
    | false => exact (last.2 ⟨last.1,h⟩).elim
    | true => rfl
  simp only [limit,Nat.one_mul] at finish
  unfold openBound at *
  exact ⟨k,last,yes,by omega⟩

def linked (o : OpenInputs) (k : Nat) (r : Trace) : Prop :=
  (o (k+1)).previous = r.history.previous ∧
  (o (k+1)).previousMs = (r.history.previousMs : Int)

/-- A fresh establish trace is supplied for each possible closing call.
    The sum here is the sum of *phase readings*. Work between the two
    timer origins or after the last tick needs separate wall-clock bounds. -/
theorem both_phases {o : OpenInputs} {gap lag : Nat} (openOK : Opening o gap lag)
    (follow : Nat → Trace)
    (next : ∀ k, Last (opened o) k → linked o k (follow k) ∧
      timed (follow k) g ∧ stable (follow k) start) :
    ∃ k i, Last (opened o) k ∧ Last (pending (follow k)) i ∧
      linked o k (follow k) ∧
      openClock o (k+1) + clock (follow k) (i+1) <
        openBound lag + gap + bound (follow k) start g := by
  obtain ⟨k,closed,_,early⟩ := open_exit openOK
  obtain ⟨link,time,agreement⟩ := next k closed
  obtain ⟨j,last,_,finish⟩ := first_exit time agreement
  exact ⟨k,j,closed,last,link,by omega⟩

end XRPL.PhaseProgress
