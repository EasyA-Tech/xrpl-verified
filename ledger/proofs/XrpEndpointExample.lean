import XrpEndpointBound
import ReachablePrior
import XrpEndpointHistory
import XrpEndpointQuality

/-! Concrete cache observations. View identifiers here carry the sole
account balance. The one-slot strand is a control-flow fixture. -/
namespace XRPL.XrpEndpointExample
open XrpEndpoint (Step Context)
open XrpEndpointStrand (observe)
open Strand (Request Dir)

def cfg : Strand.Config := {xrpIn := true,base := 62}
def inputs : Context := ⟨7,true,false,false,false,false,false,true,0,false,false⟩
def endpoint := XrpEndpoint.build inputs

def load (v : Nat) : XrpEndpointSend.State :=
  ⟨⟨true,false,false,0,1,0,0,v,10,5⟩,none,[],[],false⟩

def src : XrpEndpointStrand.Source := ⟨endpoint,load,fun _ u => u.row.balance⟩
def respond := observe (fun _ => src)
def capped := Strand.run cfg [{}] (some 40) 70 respond
def first : Request := ⟨0,.reverse,70,62,62,{},0⟩
def second : Request := ⟨0,.forward,40,62,62,⟨some ⟨47,47⟩,0,false⟩,1⟩

theorem construction : (XrpEndpoint.make inputs).step = some endpoint ∧
    XrpEndpointSend.balance (load 62) endpoint = 47 ∧
    XrpEndpointSend.balance (load 62) (XrpEndpoint.build {inputs with crossing := true}) = 52 := by
  decide

theorem actual : capped.success = true ∧ capped.amount = ⟨40,40⟩ ∧
    capped.sandbox = some 22 ∧ capped.trace = [first,second] ∧ capped.limit = some (0,40) := by
  decide

theorem recorded : Reachable.Capped respond second := by
  have hit : second ∈ capped.trace := by rw [actual.2.2.2.1];simp
  exact ReachableForward.trace (XrpEndpointBound.reachable ..) hit rfl

/-- This synthetic request has a smaller prior input than its budget. -/
def arbitrary : Request := {second with amount := 2,prior := ⟨some ⟨1,1⟩,0,false⟩}

theorem distinct_contracts :
    Reachable.Local cfg respond ∧ ¬StrandBound.Contracts cfg respond := by
  refine ⟨XrpEndpointBound.reachable ..,?_⟩
  intro strong
  have invalid := strong.forward arbitrary ⟨1,1⟩ rfl rfl rfl
  exact (by decide : ¬ (respond arbitrary).amount.get ≤ 1) invalid

def moves : List XrpEndpointHistory.Action :=
  [⟨{endpoint with last := true},500,none⟩,⟨endpoint,70,none⟩,⟨endpoint,70,some 47⟩]

theorem deferred :
    let z := XrpEndpointHistory.replay (load 62) moves
    z.1.row.balance = 515 ∧ z.2 = 47 ∧ (XrpEndpointSend.view z.1).balance = 15 ∧
      XrpEndpointSend.balance z.1 endpoint = 0 := by decide

theorem mismatch_warning : XrpEndpoint.validate endpoint 47 40 (some 47) = (true,40) ∧
    XrpEndpoint.validate endpoint 39 40 (some 40) = (false,39) ∧
    XrpEndpoint.move endpoint 47 40 false (some 47) = (0,some 47) := by decide

end XRPL.XrpEndpointExample
