import PathRoute
import RouteSample

namespace XRPL.PathExamples
open PathField PathBits PathProof PathSplit PathRoute
open FlowInterface (Element PathAsset)
open MptEndpointExample
open RouteSample
open FlowInterfaceIntegral (amount)
set_option maxRecDepth 8192

def omitted : Paths := [[⟨none,some (.currency 0),none⟩]]
def zeros : Paths := [[⟨some 0,some (.currency 0),some 0⟩]]
def emptyFlags : Paths := [[⟨some 0,none,none⟩]]
def explicitPath : Paths := [[RouteBuild.account 84]]
def packet := set request explicitPath
def q := FlowInterface.query 0 packet

theorem alias_raw : encode zeros ≠ encode omitted := by decide
theorem same (tail : List Nat) :
    parse (encode zeros ++ tail) = some (omitted,tail) ∧
    parse (encode omitted ++ tail) = some (omitted,tail) ∧ localOK omitted = true := by
  have a : ValidPaths zeros := by
    simp [ValidPaths,PathSplit.Nonempty,zeros,Legal,Valid,Small,Fit]
    decide
  have b : ValidPaths omitted := by
    simp [ValidPaths,PathSplit.Nonempty,omitted,Legal,Valid,Small,Fit]
    decide
  exact ⟨encoded a _,encoded b _,rfl⟩

theorem rejected (env : RouteFactory.Env) (w : RouteSlots.Services) (base : Nat)
    (x : FlowInterface.Packet) (tail : List Nat) :
    run env w base x (encode emptyFlags ++ tail) = none := by
  have v : ValidPaths emptyFlags := by
    simp [ValidPaths,PathSplit.Nonempty,emptyFlags,Legal,Valid,Small,Fit]
    decide
  rw [run,encoded v]
  rfl

theorem decoded (tail : List Nat) :
    parse (encode explicitPath ++ tail) = some (explicitPath,tail) := by
  have v : ValidPaths explicitPath := by
    simp [ValidPaths,PathSplit.Nonempty,explicitPath,RouteBuild.account,Legal,Valid,Small,Fit]
    decide
  exact encoded v _

theorem dedup : RouteBuild.run q (RouteFactory.factory ledger) = ⟨0,[steps],false⟩ := by decide

theorem result : RouteSlots.execute ledger services 0 packet =
    ⟨0,amount token 44,amount token 40,4,[]⟩ := by
  have ready' : runner.build q = ⟨0,[0]⟩ := by
    change RouteBuild.build (RouteFactory.factory ledger) q = _
    rw [RouteBuild.build,dedup]
    rfl
  have yes : (runner.build q).code = 0 := by rw [ready']
  have valid : FlowInterfaceIntegral.normalized packet = true := rfl
  change FlowInterfaceIntegral.flow FlowInterfaceExample.rules runner 0 packet = _
  rw [FlowInterfaceIntegral.active valid yes]
  let j := RouteSlots.request ledger services 0 packet
  have link : RouteSlots.source ledger services j = actual := by
    have paths : RouteSlots.routes ledger (FlowInterface.query 0 packet) =
        RouteSlots.routes ledger (FlowInterface.query 0 request) := by
      change (RouteBuild.run q _).strands = (RouteBuild.run query _).strands
      rw [dedup,chosen]
    have slots (i : Nat) : RouteSlots.slot ledger j i = RouteSlots.slot ledger job i := by
      exact congrArg (fun xs : List (List RouteBuild.Step) => (xs[i]?).getD []) paths
    simp only [actual,RouteSlots.source,slots]
    rfl
  change FlowInterfaceIntegral.wrap j
    (FlowFinish.publish 0 (FlowEngine.run cfg (FlowStrand.market (RouteSlots.source ledger services j))
      ops 0 (runner.build q).slots)) = _
  rw [link,ready',committed]
  rfl

theorem wire_to_result (tail : List Nat) :
    run ledger services 0 request (encode explicitPath ++ tail) =
      some (⟨0,amount token 44,amount token 40,4,[]⟩,tail) := by
  rw [run,decoded]
  exact congrArg (fun r => some (r,tail)) result

end XRPL.PathExamples
