import RouteSlots
import FlowInterfaceBounds

/-! Combine the observed step contracts with the actual path-set
    builder to check delivered and charged amounts. -/
namespace XRPL.RouteCaps
open RouteSlots
open FlowInterfaceIntegral (normalized maximum)
open FlowInterfaceBounds (amounts)

variable {e : RouteFactory.Env} {w : Services} {base : Nat} {x : FlowInterface.Packet}
  {f : FlowEngine.Fill}

theorem rejected (h : (RouteBuild.run (FlowInterface.query base x) (RouteFactory.factory e)).code ≠ 0) :
    execute e w base x = FlowInterface.failed base
      (RouteBuild.run (FlowInterface.query base x) (RouteFactory.factory e)).code := by
  exact FlowInterfaceRoute.rejected
    (build:=(world e w).build) (engine:=FlowInterfaceIntegral.engine e.rules (world e w)) h

theorem charge (valid : normalized x = true) (ok : (execute e w base x).code = 0)
    (honest : ReachableMix.Honest (source e w (request e w base x))) :
    let a := amounts (execute e w base x)
    StrandBound.Fits (maximum x) a.pay ∧ a.get ≤ x.deliver.mantissa ∧ StepTotal.valid a :=
  FlowInterfaceBounds.from_strands (w:=world e w) (r:=e.rules) (base:=base)
    valid ok (ReachableMix.valid honest)

theorem receipts (valid : normalized x = true) (ok : (execute e w base x).code = 0) :
    amounts (execute e w base x) = FlowAccounting.tally (state e w base x).saved ∧
    ∀ p ∈ (state e w base x).saved, p.quote.success = true ∧ 0 < p.quote.amount.get ∧
      (∃ path, (routes e (FlowInterface.query base x))[p.request.index]? = some path ∧
        path ≠ [] ∧ (RouteSeen.out path).Nodup ∧
        ∃ z, RouteChain.follow (RouteChain.beginAt (FlowInterface.query base x)) path = some z ∧
          RouteChain.done (FlowInterface.query base x) z) := by
  obtain ⟨eq,all⟩ := FlowInterfaceBounds.receipts (w:=world e w)
    (r:=e.rules) (base:=base) valid ok
  refine ⟨eq,?_⟩
  intro p h
  obtain ⟨_,yes,pos,_⟩ := all p h
  obtain ⟨ne,uniq,trace,_⟩ := receipt h
  exact ⟨yes,pos,_,(selected (entered h).1).1,ne,uniq,trace⟩

theorem saved (h : f ∈ (state e w base x).saved)
    (honest : ReachableMix.Honest (source e w (request e w base x))) :
    let j := request e w base x
    let src := source e w j
    let r := f.request
    let z := FlowStrand.single src r
    let direct := Strand.walk (FlowStrand.setup src r) (src.route r).steps
      r.maximum r.target (src.route r).ask
    z.sandbox = some f.quote.view ∧ direct.steps.length = (slot e j r.index).length ∧
      StrandPath.Path direct.steps 0 direct.steps.length f.quote.amount.pay f.quote.amount.get := by
  obtain ⟨_,ok,eq⟩ := entered h
  rw [eq] at ok ⊢
  let src := source e w (request e w base x)
  let r := f.request
  have yes : (FlowStrand.single src r).success = true := ok
  obtain ⟨len,path,_⟩ := StrandResult.chain (cfg:=FlowStrand.setup src r)
    (steps:=(src.route r).steps) (maximum:=r.maximum) (target:=r.target)
    (honest r).stored yes
  refine ⟨FlowStrand.backed ok,?_,path⟩
  exact len.trans (List.length_replicate ..)

end XRPL.RouteCaps
