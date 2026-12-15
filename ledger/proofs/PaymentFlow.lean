import PaymentChoice
import RouteCaps
import PathRoute

/-! Link the actual path branch call to the route-building service and
    successive fills. Other branches use the supplied common/legacy facts. -/
namespace XRPL.PaymentFlow
open RouteFactory (Env)
open RouteSlots (Services)
open ApplyPayment (Packet prepare route maxSource)
open PaymentApply
open PaymentChoice (path)
open FlowInterface (Output)
open FlowInterfaceIntegral (normalized)
open FlowInterfaceBounds (amounts)

def wire (x : Packet) (f : Facts) :=
  RippleCalculate.packet (call x f.paths.isOpen) f.paths.rate

def factory (e : Env) (w : Services) (f : Facts) : Facts :=
  {f with paths := {f.paths with flow := fun y => some (RouteSlots.execute e w f.paths.base y)}}

def result (e : Env) (w : Services) (x : Packet) (f : Facts) :=
  RouteSlots.execute e w f.paths.base (wire x f)
def apply (e : Env) (w : Services) (x : Packet) (f : Facts) :=
  run e.rules x (factory e w f)
def ledger (e : Env) (w : Services) (x : Packet) (f : Facts) :=
  RouteSlots.state e w f.paths.base (wire x f)
def Ready (e : Env) (x : Packet) (f : Facts) :=
  (prepare e.rules x f.common).code = 0 ∧ route e.rules x = .ripple ∧ f.paths.deposit = 0

variable {e : Env} {w : Services} {x : Packet} {f : Facts}

theorem invoked :
    PaymentBranch.invoke (factory e w f).paths (call x (factory e w f).paths.isOpen) =
      result e w x f := rfl

theorem calculation (h : Ready e x f) :
    path x (factory e w f) = PaymentBranch.finish x.amount x.deliverMin (result e w x f) := by
  unfold path
  rw [PaymentBranch.run,if_neg (show ¬ (factory e w f).paths.deposit ≠ 0 from fun g => g h.2.2)]
  rfl

theorem branch (h : Ready e x f) :
    let v := PaymentBranch.finish x.amount x.deliverMin (result e w x f)
    apply e w x f = ⟨prepare e.rules x f.common,v.code,v.threw,v.delivered,some v,none,none⟩ := by
  unfold apply
  rw [PaymentChoice.path_run (f:=factory e w f) h.1 h.2.1,calculation h]
  rfl

theorem accepted (h : Ready e x f) :
    Accepted (apply e w x f) ↔ (result e w x f).code = 0 ∧
      (PaymentBranch.equal (result e w x f).actualOut x.amount = true ∨
       PaymentBranch.below x.deliverMin (result e w x f).actualOut = some false) := by
  rw [branch h]
  exact PaymentDecision.done

theorem raw (h : Ready e x f) :
    ((apply e w x f).ripple.bind PaymentBranch.Result.output) = some (result e w x f) := by
  rw [branch h]
  exact PaymentBranch.applied .. 

theorem error (h : Ready e x f) (bad : (result e w x f).code ≠ 0) :
    (result e w x f).view = f.paths.base ∧
      (apply e w x f).code = PaymentBranch.remap (result e w x f).code ∧
      (apply e w x f).delivered = none := by
  rw [branch h,PaymentMinimum.failure bad]
  exact ⟨FlowInterfaceRoute.unchanged (build:=(RouteSlots.world e w).build)
    (engine:=FlowInterfaceIntegral.engine e.rules (RouteSlots.world e w))
    (x:=wire x f) (base:=f.paths.base) bad,rfl,rfl⟩

theorem published (h : Ready e x f) (valid : normalized (wire x f) = true)
    (ok : Accepted (apply e w x f)) :
    (result e w x f).view = (ledger e w x f).ledger.view ∧
    (result e w x f).removable = [] ∧
    PathProof.localOK (wire x f).paths = true := by
  have passed := ((accepted h).mp ok).1
  have good := (FlowInterfaceIntegral.success (r:=e.rules) (w:=RouteSlots.world e w)
    (base:=f.paths.base) valid).mp passed
  have stamp := PathRoute.admission (FlowInterface.query f.paths.base (wire x f))
    (RouteFactory.factory e) good.1
  have eq := (FlowInterfaceIntegral.commit (r:=e.rules) (w:=RouteSlots.world e w)
    (base:=f.paths.base) valid passed).2
  unfold result RouteSlots.execute
  rw [eq]
  exact ⟨rfl,rfl,stamp⟩

theorem debits (h : Ready e x f) (valid : normalized (wire x f) = true)
    (ok : Accepted (apply e w x f)) (nonneg : (maxSource x).negative = false)
    (honest : ReachableMix.Honest (RouteSlots.source e w
      (RouteSlots.request e w f.paths.base (wire x f)))) :
    (result e w x f).actualIn.mantissa ≤ (maxSource x).mantissa ∧
    (result e w x f).actualOut.mantissa ≤ x.amount.mantissa ∧
    StepTotal.valid (amounts (result e w x f)) := by
  have pass := ((accepted h).mp ok).1
  have c := RouteCaps.charge (e:=e) (w:=w) (base:=f.paths.base) valid pass honest
  exact ⟨c.1 _ (RippleTerms.spend (x:=call x f.paths.isOpen) nonneg),c.2⟩

theorem receipts (h : Ready e x f) (valid : normalized (wire x f) = true)
    (ok : Accepted (apply e w x f)) :
    amounts (result e w x f) = FlowAccounting.tally (ledger e w x f).saved ∧
    ∀ p ∈ (ledger e w x f).saved, p.quote.success = true ∧ 0 < p.quote.amount.get ∧
      (∃ steps, (RouteSlots.routes e (FlowInterface.query f.paths.base (wire x f)))[p.request.index]? =
        some steps ∧ steps ≠ [] ∧ (RouteSeen.out steps).Nodup ∧
        ∃ z, RouteChain.follow (RouteChain.beginAt (FlowInterface.query f.paths.base (wire x f)))
          steps = some z ∧ RouteChain.done (FlowInterface.query f.paths.base (wire x f)) z) :=
  RouteCaps.receipts valid ((accepted h).mp ok).1

end XRPL.PaymentFlow
