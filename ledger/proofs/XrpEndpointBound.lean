import XrpEndpointStrand
import ReachableMix

/-! The reachable-input contract for an XRP slot. No assumption relates
an arbitrary supplied prior cache to the new request. -/
namespace XRPL.XrpEndpointBound
open XrpEndpointStrand (Source observe mixed reply)
open Reachable (Local Produced)
open Strand (Config Request Observe)
open BookStep (Amounts)

variable {cfg : Config} {src : Nat → Source} {m : Nat → Option Source} {other : Observe}
    {i : Nat} {a : Amounts}

theorem unit (made : Produced (observe src) i a) : a.pay = a.get := by
  obtain ⟨q,_,ordinary,_,rfl⟩ := made
  exact (XrpEndpointStrand.unit_rate (s := src q.index) ordinary).1

theorem reachable (cfg : Config) (src : Nat → Source) : Local cfg (observe src) where
  stored := XrpEndpointStrand.coherent src
  reverse q dir _ := XrpEndpointStrand.reverse (s := src q.index) dir
  forward q dir _ _ made cap _ :=
    XrpEndpointStrand.forward (s := src q.index) dir (Nat.le_trans cap (Nat.le_of_eq (unit made)))
  retry s target _ _ _ _ := XrpEndpointStrand.retry_cap cfg s target

def select (m : Nat → Option Source) (other : Observe) (i : Nat) : Observe :=
  match m i with
  | some endpoint => observe (fun _ => endpoint)
  | none => other

theorem dispatch (m : Nat → Option Source) (other : Observe) :
    mixed m other = ReachableMix.family (select m other) := by
  funext q
  simp only [mixed,ReachableMix.family,select,observe]
  cases m q.index <;> rfl

theorem mixed_local (m : Nat → Option Source) (h : Local cfg other) :
    Local cfg (mixed m other) := by
  rw [dispatch]
  apply ReachableMix.local_family
  intro i
  unfold select
  split
  · exact reachable _ _
  exact h

theorem forward {q : Request} {steps : List Strand.Cache} {maximum : Option Nat} {target : Nat}
    (h : Local cfg other) (hit : q ∈ (Strand.run cfg steps maximum target (mixed m other)).trace)
    (dir : q.dir = .forward) {endpoint : Source} (atSlot : m q.index = some endpoint) :
    ∃ a, q.prior.amount = some a ∧ a.pay = a.get ∧ q.amount ≤ a.pay ∧
      (reply endpoint q).amount.get ≤ a.get := by
  obtain ⟨a,prior,made,le⟩ := ReachableForward.trace (mixed_local m h) hit dir
  rw [dispatch,ReachableMix.produced_iff,select,atSlot] at made
  have eq := unit made
  exact ⟨a,prior,eq,le,XrpEndpointStrand.forward dir (by omega)⟩

theorem compatible {src : FlowStrand.Source} (choose : FlowRound.Request → Nat → Option Source)
    (rest : FlowRound.Request → Observe)
    (ready : ∀ q, Local (FlowStrand.setup src q) (rest q))
    (dispatches : ∀ q, (src.route q).ask = mixed (choose q) (rest q)) :
    FlowStrand.Valid (FlowStrand.market src) := by
  apply ReachableMix.valid
  intro q
  rw [dispatches]
  exact mixed_local _ (ready q)

end XRPL.XrpEndpointBound
