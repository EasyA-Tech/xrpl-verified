import PaymentDelivery
import PathExamples
import ApplyPaymentClaim

/-! Two applications sharing identical execution, but different
    minimum-delivery constraints. -/
namespace XRPL.PaymentRouteCase
open MptEndpointExample (token steps cfg)
open RouteSample (services job actual chosen committed)
open FlowInterfaceIntegral (amount)
open PathExamples (explicitPath)
open PaymentFlow (wire Ready result)
set_option maxRecDepth 8192

def rules : Activation.Rules :=
  ⟨[],AmendmentTable.featureMPTokensV1.id :: FlowInterfaceExample.rules.ledger⟩
def ledger : RouteFactory.Env := {RouteSample.ledger with rules := rules}
def runner := RouteSlots.world ledger services

def request (k : Nat) : ApplyPayment.Packet :=
  {account := 7,destination := 8,amount := amount token 60,sendMax := some (amount token 44),
   deliverMin := some (amount token k),paths := some explicitPath,flags := 0x20000,fee := 10,payer := 7}

def facts : PaymentApply.Facts :=
  ⟨{src := some {},dst := some {}},{},⟨0,false,0,0,fun _ => none⟩⟩

theorem before : ApplyPaymentClaim.claim rules (request 40) none {} = 0 ∧
    ApplyPaymentClaim.claim rules (request 41) none {} = 0 := by decide

theorem extra (k : Nat) : ApplyPaymentFlight.extra rules (request k) none = true := by rfl

theorem flight : ApplyPaymentFlight.flight rules (request 40) none = 0 ∧
    ApplyPaymentFlight.flight rules (request 41) none = 0 := by decide

def command := wire (request 40) facts
def query := FlowInterface.query 0 command
def outcome (k : Nat) := PaymentFlow.apply ledger services (request k) facts

theorem constant (k : Nat) : wire (request k) facts = command := rfl

theorem apply_ready (k : Nat) : Ready ledger (request k) facts := ⟨rfl,rfl,rfl⟩

theorem dispatch : RouteBuild.run query (RouteFactory.factory ledger) =
    ⟨0,[steps],false⟩ := by decide

theorem output (k : Nat) : result ledger services (request k) facts =
    ⟨0,amount token 44,amount token 40,4,[]⟩ := by
  have ready' : runner.build query = ⟨0,[0]⟩ := by
    change RouteBuild.build (RouteFactory.factory ledger) query = _
    rw [RouteBuild.build,dispatch]
    rfl
  have yes : (runner.build query).code = 0 := by rw [ready']
  have valid : FlowInterfaceIntegral.normalized command = true := rfl
  change FlowInterfaceIntegral.flow rules runner 0 command = _
  rw [FlowInterfaceIntegral.active valid yes]
  let j := RouteSlots.request ledger services 0 command
  have link : RouteSlots.source ledger services j = actual := by
    have paths : RouteSlots.routes ledger (FlowInterface.query 0 command) =
        RouteSlots.routes RouteSample.ledger (FlowInterface.query 0 MptEndpointExample.request) := by
      change (RouteBuild.run query _).strands = (RouteBuild.run MptEndpointExample.query _).strands
      rw [dispatch,chosen]
    have slots (i : Nat) : RouteSlots.slot ledger j i = RouteSlots.slot RouteSample.ledger job i := by
      exact congrArg (fun xs : List (List RouteBuild.Step) => (xs[i]?).getD []) paths
    simp only [actual,RouteSlots.source,slots]
    rfl
  change FlowInterfaceIntegral.wrap j
    (FlowFinish.publish 0 (FlowEngine.run cfg (FlowStrand.market (RouteSlots.source ledger services j))
      MptEndpointExample.ops 0 (runner.build query).slots)) = _
  rw [link,ready',committed]
  rfl

theorem exact_threshold (k : Nat) (upper : k ≤ 60) :
    PaymentApply.Accepted (outcome k) ↔ k ≤ 40 := by
  unfold outcome
  have h := PaymentDelivery.enough (w:=services) (apply_ready k) rfl
    (m:=amount token k) rfl rfl ⟨rfl,rfl⟩ upper
  rw [h,output]
  exact and_iff_right rfl

theorem at_limit : (outcome 40).code = 0 ∧
    (outcome 40).delivered = some (amount token 40) := by
  unfold outcome
  rw [PaymentFlow.branch (apply_ready 40),output]
  exact ⟨rfl,rfl⟩

theorem above_limit : (outcome 41).code = 101 ∧ (outcome 41).delivered = none ∧
    ((outcome 41).ripple.bind PaymentBranch.Result.output).map FlowInterface.Output.view = some 4 := by
  unfold outcome
  rw [PaymentFlow.branch (apply_ready 41),output]
  exact ⟨rfl,rfl,rfl⟩

end XRPL.PaymentRouteCase
