import ReachableForward
import FlowStrand

/-! Choose a different responder for each slot and lift local obligations
to the multistrand engine without bounding arbitrary forward inputs. -/
namespace XRPL.ReachableMix
open Strand (Observe Config)
open Reachable (Local Produced)

def family (g : Nat → Observe) : Observe := fun q => g q.index q

def mix (choose : Nat → Bool) (left right : Observe) : Observe :=
  family (fun i => if choose i then left else right)

variable {cfg : Config} {g : Nat → Observe} {left right : Observe} {i : Nat}
  {a : BookStep.Amounts}

theorem produced_iff : Produced (family g) i a ↔ Produced (g i) i a := by
  constructor
  · rintro ⟨q,rfl,d,ok,eq⟩
    exact ⟨q,rfl,d,ok,eq⟩
  rintro ⟨q,rfl,d,ok,eq⟩
  exact ⟨q,rfl,d,ok,eq⟩

theorem local_family (h : ∀ i, Local cfg (g i)) : Local cfg (family g) where
  stored q := (h q.index).stored q
  reverse q := (h q.index).reverse q
  forward q dir a old origin := (h q.index).forward q dir a old (produced_iff.mp origin)
  retry s n := (h 0).retry s n

theorem local_mix (choose : Nat → Bool) (l : Local cfg left) (r : Local cfg right) :
    Local cfg (mix choose left right) := by
  apply local_family
  intro i
  split
  · exact l
  exact r

def Honest (s : FlowStrand.Source) :=
  ∀ q, Local (FlowStrand.setup s q) (s.route q).ask

theorem valid {src : FlowStrand.Source} (h : Honest src) :
    FlowStrand.Valid (FlowStrand.market src) := by
  intro q a hit
  obtain ⟨lo,_,hi⟩ := ReachableForward.bounds (maximum := q.maximum) (target := q.target)
    (steps := (src.route q).steps) (h q) hit
  exact ⟨lo,hi⟩

theorem capped {src : FlowStrand.Source} (h : Honest src) (cfg : FlowRound.Config)
    (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) :
    FlowStrand.Within cfg.terms
      (FlowEngine.execute cfg (FlowStrand.market src) ops base slots).state :=
  FlowStrand.capped (valid h) cfg ops base slots

theorem amounts {src : FlowStrand.Source} (h : Honest src) {cfg : FlowRound.Config}
    {ops : FlowCleanup.Query} {base : Nat} {slots : List Nat}
    (hit : (FlowEngine.run cfg (FlowStrand.market src) ops base slots).code = 0) :
    let a := (FlowEngine.run cfg (FlowStrand.market src) ops base slots).amount
    StrandBound.Fits cfg.terms.maximum a.pay ∧ a.get ≤ cfg.terms.target ∧ StepTotal.valid a := by
  have bounds := capped h cfg ops base slots
  have safe := (FlowOutcome.ok.mp hit).2.1
  rw [FlowOutcome.commit hit]
  exact ⟨bounds.1,bounds.2,safe⟩

end XRPL.ReachableMix
