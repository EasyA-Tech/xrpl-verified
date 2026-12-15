import Consensus

/-!
Local progress rules, in integer milliseconds. Source correspondence and
the exact timing and scheduling assumptions are in Progress.md.
-/
namespace XRPL.Progress
open XRPL.Consensus

structure OpenLedger where
  pending : Bool
  previous : Nat
  closed : Nat
  validated : Nat
  previousMs : Int
  sinceMs : Int
  openMs : Nat
  resolutionSec : Nat

def idleMs (o : OpenLedger) : Int := max 15000 (2000 * (o.resolutionSec : Int))

def shouldCloseLedger (o : OpenLedger) : Bool :=
  if o.previousMs < -1000 ∨ o.previousMs > 600000 ∨ o.sinceMs > 600000 then true
  else if o.closed + o.validated > o.previous / 2 then true
  else if !o.pending then decide (o.sinceMs ≥ idleMs o)
  else if o.openMs < 2000 then false
  else if (o.openMs : Int) < o.previousMs.tdiv 2 then false
  else true

theorem half_comparison (ms : Int) (elapsed : Nat) :
    ms.tdiv 2 ≤ (elapsed : Int) ↔ ms < 2*(elapsed : Int)+2 := by
  rw [Int.tdiv_eq_ediv]
  have hs : (2 : Int).sign = 1 := by decide
  split <;> omega

/-- Exact predicate including exceptional time readings and counted peers. -/
theorem close_iff (o : OpenLedger) :
    shouldCloseLedger o = true ↔
    o.previousMs < -1000 ∨ 600000 < o.previousMs ∨ 600000 < o.sinceMs ∨
    o.previous < 2*(o.closed + o.validated) ∨
    (o.pending = false ∧ idleMs o ≤ o.sinceMs) ∨
    (o.pending = true ∧ 2000 ≤ o.openMs ∧ o.previousMs < 2*(o.openMs : Int)+2) := by
  have h := half_comparison o.previousMs o.openMs
  unfold shouldCloseLedger
  cases hp : o.pending <;> simp [hp, h] <;> omega

theorem close_pending {o : OpenLedger} (hp : o.pending = true) (ht : 300000 ≤ o.openMs) :
    shouldCloseLedger o = true := by
  simp [close_iff, hp]
  omega

theorem close_idle {o : OpenLedger} (hp : o.pending = false) (hr : o.resolutionSec ≤ 120)
    (ht : 240000 ≤ o.sinceMs) : shouldCloseLedger o = true := by
  simp [close_iff, hp]
  unfold idleMs
  omega

/-- A negative clock offset can delay the idle branch. Use a separate
bound on the distance between this signed clock and the open timer. -/
theorem close_deadline {o : OpenLedger} {lag : Nat} (hr : o.resolutionSec ≤ 120)
    (offset : (o.openMs : Int) ≤ o.sinceMs + lag)
    (time : max 300000 (240000+lag) ≤ o.openMs) : shouldCloseLedger o = true := by
  cases hp : o.pending with
  | true => exact close_pending hp (by omega)
  | false => exact close_idle hp hr (by omega)

theorem close_boundary :
    let busy : OpenLedger := ⟨true, 0, 0, 0, 600000, 0, 299999, 120⟩
    let idle : OpenLedger := ⟨false, 0, 0, 0, 0, 239999, 300000, 120⟩
    shouldCloseLedger busy = false ∧ shouldCloseLedger {busy with openMs := 300000} = true ∧
    shouldCloseLedger idle = false ∧ shouldCloseLedger {idle with sinceMs := 240000} = true := by
  decide

def readyTime (r : Round) : Nat :=
  if r.previous*3/4 ≤ r.total then 1951 else max 1951 (r.previousMs+1950)

theorem ready_iff (r : Round) : ready r ↔ readyTime r ≤ r.elapsedMs := by
  unfold ready readyTime
  split <;> omega

theorem supported_yes {r : Round} (hr : readyTime r ≤ r.elapsedMs) (hp : 0 < r.total)
    (support : 4*(r.total+r.proposing.toNat) ≤ 5*(r.agree+r.proposing.toNat)) :
    checkConsensus r = .yes := by
  exact (yes_iff r).mpr ⟨(ready_iff r).mpr hr, Or.inr ⟨hp, Or.inr support⟩⟩

theorem alone_iff {r : Round} (hp : r.total = 0) :
    checkConsensus r = .yes ↔ max (readyTime r) 15001 ≤ r.elapsedMs := by
  rw [yes_iff, ready_iff]
  simp [reachedSpec, hp]
  omega

def decisionTime (prev : Nat) : Nat :=
  max (prev + 1950) (min (max (prev * 10) 15000) 120000 + 1)

/-- At this time every path through the helper yields a result other
than No. MovedOn and Expired are included. -/
theorem decision_deadline {r : Round} (time : decisionTime r.previousMs ≤ r.elapsedMs) :
    checkConsensus r ≠ .no := by
  unfold decisionTime at time
  unfold checkConsensus
  have minWait : ¬r.elapsedMs ≤ 1950 := by omega
  have participants : ¬(r.total < r.previous*3/4 ∧ r.elapsedMs < r.previousMs+1950) := by omega
  have expire : r.elapsedMs > min (max (r.previousMs * 10) 15000) 120000 := by omega
  simp only [minWait, participants, expire, if_true, if_false]
  split <;> simp
  split <;> simp

theorem decision_cap {r : Round} (prev : r.previousMs ≤ 118051) (elapsed : 120001 ≤ r.elapsedMs) :
    checkConsensus r ≠ .no := by
  apply decision_deadline
  unfold decisionTime
  omega

/-- The 120 second cap only applies to the final expiry test.
The earlier participation hold can still make the helper return No. -/
theorem longer_wait :
    let r : Round := ⟨4, 1, 1, 0, 120000, 120001, false, false⟩
    checkConsensus r = .no ∧ checkConsensus {r with elapsedMs := 121950} = .yes := by
  decide

/-- A conditional sampling model. A poll trace starts at zero and
advances by between one and gap milliseconds per observation. -/
def Polls (clock : Nat → Nat) (gap : Nat) : Prop :=
  clock 0 = 0 ∧ 0 < gap ∧ ∀ i, clock i < clock (i+1) ∧ clock (i+1) ≤ clock i + gap

theorem sample_crossing {clock : Nat → Nat} {gap : Nat} (polls : Polls clock gap) (deadline : Nat) :
    ∃ i ≤ deadline, deadline ≤ clock i ∧ clock i < deadline + gap := by
  obtain ⟨zero, pos, step⟩ := polls
  induction deadline with
  | zero => exact ⟨0, by omega, by omega, by omega⟩
  | succ d ih =>
    obtain ⟨i, _, _, _⟩ := ih
    by_cases enough : d+1 ≤ clock i
    · exact ⟨i, by omega, by omega, by omega⟩
    · have h := step i
      exact ⟨i+1, by omega, by omega, by omega⟩

theorem eventually_close (obs : Nat → OpenLedger) (gap lag : Nat)
    (polls : Polls (fun i => (obs i).openMs) gap)
    (resolution : ∀ i, (obs i).resolutionSec ≤ 120)
    (offset : ∀ i, ((obs i).openMs : Int) ≤ (obs i).sinceMs + lag) :
    ∃ i, (obs i).openMs < max 300000 (240000+lag) + gap ∧ shouldCloseLedger (obs i) = true := by
  obtain ⟨i, _, after, before⟩ := sample_crossing polls (max 300000 (240000+lag))
  exact ⟨i, before, close_deadline (resolution i) (offset i) after⟩

theorem eventually_decide (obs : Nat → Round) (gap prev : Nat)
    (polls : Polls (fun i => (obs i).elapsedMs) gap)
    (fixed : ∀ i, (obs i).previousMs = prev) :
    ∃ i, (obs i).elapsedMs < decisionTime prev + gap ∧ checkConsensus (obs i) ≠ .no := by
  obtain ⟨i, _, after, before⟩ := sample_crossing polls (decisionTime prev)
  exact ⟨i, before, decision_deadline (by rw [fixed i]; exact after)⟩

theorem eventually_yes (obs : Nat → Round) (gap stabilization : Nat)
    (polls : Polls (fun i => (obs i).elapsedMs) gap)
    (participants : ∀ i, stabilization ≤ (obs i).elapsedMs →
      (obs i).previous*3/4 ≤ (obs i).total ∧ 0 < (obs i).total)
    (support : ∀ i, stabilization ≤ (obs i).elapsedMs →
      4*((obs i).total+(obs i).proposing.toNat) ≤ 5*((obs i).agree+(obs i).proposing.toNat)) :
    ∃ i, (obs i).elapsedMs < max 1951 stabilization + gap ∧ checkConsensus (obs i) = .yes := by
  obtain ⟨i, _, after, before⟩ := sample_crossing polls (max 1951 stabilization)
  change max 1951 stabilization ≤ (obs i).elapsedMs at after
  have hs : stabilization ≤ (obs i).elapsedMs := by omega
  obtain ⟨enough, pos⟩ := participants i hs
  refine ⟨i, before, supported_yes ?_ pos (support i hs)⟩
  rw [readyTime, if_pos enough]
  omega

theorem expiration_boundary :
    let r : Round := ⟨4, 4, 0, 0, 12000, 120000, false, false⟩
    checkConsensus r = .no ∧ checkConsensus {r with elapsedMs := 120001} = .expired := by
  decide

#print axioms half_comparison
#print axioms close_iff
#print axioms close_pending
#print axioms close_idle
#print axioms close_deadline
#print axioms close_boundary
#print axioms ready_iff
#print axioms supported_yes
#print axioms alone_iff
#print axioms decision_deadline
#print axioms decision_cap
#print axioms longer_wait
#print axioms sample_crossing
#print axioms eventually_close
#print axioms eventually_decide
#print axioms eventually_yes
#print axioms expiration_boundary

end XRPL.Progress
