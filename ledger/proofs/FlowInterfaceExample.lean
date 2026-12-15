import FlowInterfaceBounds
import FlowExample

/-! A negative XRP maximum selects XRP with no numeric cap. A two-offer
    XRP to MPT payment and a short payment use the multi-strand examples. -/
namespace XRPL.FlowInterfaceExample
open FlowInterface FlowInterfaceIntegral

def rules : Activation.Rules :=
  ⟨[],[AmendmentTable.fixFillOrKill.id,AmendmentTable.fixCleanup3_5_0.id,
    AmendmentTable.featureMPTokensV2.id]⟩

def request (target : Nat) : Packet :=
  ⟨amount StepSample.token target,7,8,[],true,false,true,.payment,none,
    some ⟨xrp,1,true,0⟩,none⟩

def fallback (_ : Job) : Engine := ⟨144,zero,zero,none,[]⟩
def book : World :=
  ⟨fun _ => ⟨0,[7]⟩,fun _ => FlowStrand.market FlowExample.source,fun _ => FlowExample.ops,fallback⟩
def retry : World :=
  ⟨fun _ => ⟨0,[1,2]⟩,fun _ => FlowExample.auction true,fun _ => FlowExample.ops,fallback⟩

theorem signed (n : Nat) :
    input (request n) = xrp ∧ maximum (request n) = none ∧
    (query 0 (request n)).sendMax = some xrp := ⟨rfl,rfl,rfl⟩

theorem fill :
    flow rules book 0 (request 47) =
      ⟨0,amount xrp 47,amount StepSample.token 47,4,[]⟩ := by
  rw [active (show normalized (request 47) = true from rfl)
    (show (book.build (query 0 (request 47))).code = 0 from rfl)]
  change wrap _ (FlowFinish.publish 0 (FlowEngine.run FlowExample.cfg
    (FlowStrand.market FlowExample.source) FlowExample.ops 0 [7])) = _
  rw [FlowExample.book]
  rfl

theorem short :
    flow rules retry 0 (request 2) =
      ⟨101,amount xrp 1,amount StepSample.token 1,0,[3,4]⟩ := by
  rw [active (show normalized (request 2) = true from rfl)
    (show (retry.build (query 0 (request 2))).code = 0 from rfl)]
  change wrap _ (FlowFinish.publish 0 (FlowEngine.output FlowExample.limit.terms
    FlowExample.rerank)) = _
  rw [FlowExample.retried.2.2.2.2]
  rfl

end XRPL.FlowInterfaceExample
