import FlowInterfaceErase
import FlowStrand

/-! Successful published amounts inherit receipt totals and fill-or-kill tests.
    A cap inequality also uses the per-strand input bound. -/
namespace XRPL.FlowInterfaceBounds
open FlowInterface FlowInterfaceIntegral
open FlowInterfaceCrossing (packet send)
open Activation (Rules enabled)
open AmendmentTable (fixFillOrKill)

def amounts (z : Output) : BookStep.Amounts := ⟨z.actualIn.mantissa,z.actualOut.mantissa⟩

variable {r : Rules} {w : World} {x : Packet} {base : Nat} {p : Crossing.Plan}

theorem complete (valid : normalized x = true) (ok : (flow r w base x).code = 0) :
    FlowFinish.Complete (config r x).terms (amounts (flow r w base x)) := by
  have done := ((success valid).mp ok).2.2
  rw [(commit valid ok).2]
  exact done

theorem from_strands (valid : normalized x = true) (ok : (flow r w base x).code = 0)
    (honest : FlowStrand.Valid (w.market (current w base x))) :
    let z := amounts (flow r w base x)
    StrandBound.Fits (maximum x) z.pay ∧ z.get ≤ x.deliver.mantissa ∧ StepTotal.valid z := by
  have bounded := FlowStrand.capped honest (config r x) (w.cleanup (current w base x))
    base (current w base x).slots
  have safe := (complete valid ok).1
  rw [(commit valid ok).2] at safe ⊢
  exact ⟨bounded.1,bounded.2,safe⟩

theorem receipts (valid : normalized x = true) (ok : (flow r w base x).code = 0) :
    let j := current w base x
    let state := (exit r w j).state
    amounts (flow r w base x) = FlowAccounting.tally state.saved ∧
    ∀ f ∈ state.saved, f.request.index ∈ j.slots ∧ f.quote.success = true ∧
      0 < f.quote.amount.get ∧
      ∀ k, x.threshold = some k → f.quote.quality ≤ k ∨ f.quote.near = true := by
  rw [(commit valid ok).2]
  let j := current w base x
  have ledger := FlowAccounting.accounts (config r x) (w.market j) (w.cleanup j) base j.slots
  refine ⟨ledger.totals,?_⟩
  intro f h
  obtain ⟨inside,good,pos,_,bound⟩ := ledger.fills f h
  exact ⟨inside,good,pos,bound⟩

theorem partial_fill (valid : normalized x = true) (ok : (flow r w base x).code = 0)
    (part : x.partialPayment = true) (pos : 0 < x.deliver.mantissa) :
    0 < (flow r w base x).actualOut.mantissa := by
  have nonzero := (complete valid ok).2.2.2.1 part
  exact Nat.pos_of_ne_zero (fun h => Nat.ne_of_gt pos (nonzero h))

theorem buy (valid : normalized (packet p.request) = true)
    (ok : (send r w base p).code = 0) (fixed : enabled r fixFillOrKill.id = true)
    (mode : p.request.sell = false) (all : p.request.partialPayment = false) :
    (send r w base p).actualOut.mantissa = p.request.deliver.mantissa := by
  have required : FlowFinish.needOutput (config r (packet p.request)).terms = true := by
    simp [FlowFinish.needOutput,config,packet,all,fixed,mode]
  exact (complete valid ok).2.2.1 required

theorem sell (valid : normalized (packet p.request) = true)
    (ok : (send r w base p).code = 0)
    (mode : p.request.sell = true ∨ enabled r fixFillOrKill.id = false)
    (all : p.request.partialPayment = false) (nonneg : p.request.sendMax.negative = false) :
    (send r w base p).actualIn.mantissa = p.request.sendMax.mantissa := by
  have required : FlowFinish.needInput (config r (packet p.request)).terms = true := by
    rcases mode with a|a
    · simp [FlowFinish.needInput,config,packet,all,a]
    · cases h : p.request.sell <;> simp [FlowFinish.needInput,config,packet,all,a,h]
  have cap : maximum (packet p.request) = some p.request.sendMax.mantissa :=
    positive rfl nonneg
  exact ((complete valid ok).2.2.2.2 required _ cap).symm

end XRPL.FlowInterfaceBounds
