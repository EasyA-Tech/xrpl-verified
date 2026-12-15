import RouteCaps
import MptEndpointExample

/-! Two holders of one token, paid through the issuer. Everything
    from the decoded route through the final output uses the same packet. -/
namespace XRPL.RouteSample
open MptEndpointExample
open RouteFactory (Env factory)
open RouteSlots (Services)
open FlowInterfaceIntegral (amount)
open FlowInterfaceExample (rules)

set_option maxRecDepth 8192

def clear : XrpEndpoint.Freeze := ⟨false,false,false,false,false,false,false,false,false,false,false⟩
def ordinary : RouteDirect.Facts :=
  ⟨false,false,none,none,clear,0,false,false,fun _ _ => 0⟩

def ledger : Env :=
  ⟨rules,fun _ _ => ⟨false,false,false,clear⟩,
    fun c _ _ _ _ => facts c.before.length,
    fun _ _ _ _ => ordinary,fun _ _ _ => {}⟩

def services : Services :=
  ⟨fun _ _ _ _ => some price,fun _ _ _ _ => none,
   fun _ _ _ => MptEndpointStrand.observe src,
   fun _ _ _ => price,fun _ _ _ => false,fun _ => ops,FlowInterfaceExample.fallback,true⟩

def runner := RouteSlots.world ledger services
def job := RouteSlots.request ledger services 0 request
def actual := RouteSlots.source ledger services job

theorem implied : RouteBuild.norm query [] =
    [RouteBuild.start query,RouteBuild.account 84,RouteBuild.account 8] := by decide

theorem strand : RouteBuild.one query (factory ledger) [] = ⟨0,steps⟩ := by decide

theorem chosen : RouteBuild.run query (factory ledger) = ⟨0,[steps],false⟩ := by
  rw [RouteBuild.run]
  simp only [show query.defaultPath = true from rfl,if_true,strand,show query.paths = [] from rfl]
  rfl

theorem ready : runner.build query = ⟨0,[0]⟩ := by
  change RouteBuild.build (factory ledger) query = _
  rw [RouteBuild.build,chosen]
  rfl

theorem path : RouteSlots.slot ledger job 0 = steps := by
  change (((RouteBuild.run query (factory ledger)).strands)[0]?).getD [] = steps
  rw [chosen]
  rfl

theorem honest_exec : ReachableMix.Honest actual :=
  fun r => MptEndpointStrand.contracts (FlowStrand.setup actual r) rates rfl

theorem quote : FlowStrand.answer actual first = quoted := by
  have size : (actual.route first).steps = [{},{}] := by
    change List.replicate (RouteSlots.slot ledger job 0).length ({} : Strand.Cache) = _
    rw [path]
    rfl
  have eq : FlowStrand.single actual first = executed := by
    rw [FlowStrand.single,size]
    rfl
  rw [FlowStrand.answer,eq]
  exact exact_quote

open FlowRound FlowEngine

theorem committed : FlowFinish.publish 0 (run cfg (FlowStrand.market actual) ops 0 [0]) =
    ⟨0,⟨44,40⟩,4,[]⟩ := by
  let a := FlowEngine.prepare cfg (FlowStrand.market actual) (initial 0 [0])
  have h : a.active = [0] := rfl
  have first' : response a 0 = quoted := quote
  have accepted : result a = ⟨[0],[0],some 0,false⟩ := by
    rw [result,h,scan,judge,first'];rfl
  have sel : selected a = some ⟨MptEndpointExample.first,quoted⟩ := by
    refine Option.map_eq_some.mpr ⟨0,by rw [accepted],?_⟩
    simp only [first'];rfl
  have ans : answers a = [quoted] := by
    simp only [answers,tried,accepted,List.filter_cons,show gate a 0 = true from rfl,
      if_true,List.filter_nil,List.map_cons,List.map_nil,first']
  have no : overflow (initial 0 [0]) a = false := by rw [overflow,sel];rfl
  have st : stop a = false := by rw [stop,accepted,count,used,ans];rfl
  have z : update ops (initial 0 [0]) a =
      ⟨⟨4,[]⟩,[0],1,0,⟨44,40⟩,[⟨MptEndpointExample.first,quoted⟩]⟩ := by
    rw [update,sel,removed,count,used,ans,accepted];rfl
  rw [run,execute,loop]
  unfold a at no st z
  simp only [show running cfg.terms (initial 0 [0]) = true from rfl,if_true,no,st,z,
    Bool.false_eq_true,if_false]
  rfl

theorem published : RouteSlots.execute ledger services 0 MptEndpointExample.request =
    ⟨0,amount token 44,amount token 40,4,[]⟩ := by
  have yes : (runner.build query).code = 0 := by rw [ready]
  have valid : FlowInterfaceIntegral.normalized MptEndpointExample.request = true := rfl
  change FlowInterfaceIntegral.flow rules runner 0 MptEndpointExample.request = _
  rw [FlowInterfaceIntegral.active valid yes]
  change FlowInterfaceIntegral.wrap job
    (FlowFinish.publish 0 (run cfg (FlowStrand.market actual) ops 0 (runner.build query).slots)) = _
  rw [ready,committed]
  rfl

end XRPL.RouteSample
