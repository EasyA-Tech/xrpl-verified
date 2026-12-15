import MptEndpointPath
import MptEndpointStrand
import FlowInterfaceExample
import OfferRate

/-! One token, two holders, a ten percent transfer fee and a binding input cap. -/
namespace XRPL.MptEndpointExample
open MptEndpointStrand (Source observe)
open FlowInterfaceIntegral (amount)
open FlowEngine FlowRound
open FlowStrand (market answer)
set_option maxRecDepth 8192

def token : OfferCreate.Asset := .mpt 2 84
def request : FlowInterface.Packet :=
  ⟨amount token 60,7,8,[],true,true,true,.payment,none,some (amount token 44),none⟩
def query := FlowInterface.query 0 request
def steps : List RouteBuild.Step := [.mpt 7 84 2 84,.mpt 84 8 2 84]
def before := MptEndpointPath.context query [] false 7 84 2 84
def after := MptEndpointPath.context query [.mpt 7 84 2 84] true 84 8 2 84
def facts (i : Nat) : MptEndpoint.Facts :=
  {funds := if i = 0 then 100 else 0, maximum := some 100, rate := 1100000000,
    prevRev := i != 0, prevFwd := i != 0}
def store (q : Strand.Request) (z : MptEndpoint.Result) : Nat :=
  if z.sent.isNone then q.sandbox else
  if q.dir = .reverse then (if q.index = 0 then 2 else 1)
  else (if q.index = 0 then 3 else 4)
def src (i : Nat) : Source :=
  {endpoint := if i = 0 then before else after
   load := fun q => if i = 0 then facts 0 else
     {facts i with funds := if q.sandbox = 3 then 44 else 0}
   store}
def price : Nat := OfferRate.encode ⟨1100000000000000,-15⟩
def source : FlowStrand.Source :=
  ⟨fun _ _ _ => some price,fun _ _ _ => none,
   fun _ => ⟨{debug := true},[{},{}],observe src⟩,
   fun _ _ => price,fun _ _ => false⟩
def cfg : Config := ⟨⟨60,some 44,true,.payment,true,none⟩,true,true⟩
def ops := FlowExample.ops
def first : Request := ⟨1,0,0,false,some 44,60⟩
def quoted : Quote := ⟨true,⟨44,40⟩,4,[],0,false,price,false⟩
def executed := FlowStrand.single source first

theorem parameters : FlowInterfaceIntegral.config FlowInterfaceExample.rules request = cfg := rfl

theorem rates : MptEndpointStrand.Rates src := by
  intro q
  simp only [src]
  split <;> exact (by decide : MptEndpoint.one ≤ 1100000000)

theorem honest : ReachableMix.Honest source :=
  fun q => MptEndpointStrand.contracts (FlowStrand.setup source q) rates rfl

theorem priced : MptEndpoint.rate before (facts 0) false = 1000000000 ∧
    MptEndpoint.rate after (facts 1) false = 1100000000 ∧
    MptEndpoint.rate after (facts 1) true = 1100000000 := by decide

def cache (x y : Nat) : Strand.Cache := ⟨some ⟨x,y⟩,0,false⟩
def c : Strand.Config := {debug := true}
def openState := Strand.init c [{},{}]
def revTail : Strand.State :=
  ⟨[{},cache 66 60],1,0,[],[Strand.ask openState 1 .reverse 60],none,none,⟨66,60⟩,true⟩
def revAll : Strand.State :=
  ⟨[cache 66 66,cache 66 60],2,0,[],revTail.trace ++ [Strand.ask revTail 0 .reverse 66],
    none,none,⟨66,66⟩,true⟩
def capped : Strand.State :=
  ⟨[cache 44 44,cache 66 60],3,0,[],revAll.trace ++
    [Strand.ask {revAll with sandbox := 0} 0 .forward 44],none,some (0,44),⟨44,44⟩,true⟩
def finished : Strand.State :=
  ⟨[cache 44 44,cache 44 40],4,0,[],capped.trace ++
    [Strand.ask capped 1 .forward 44],none,some (0,44),⟨44,40⟩,true⟩

theorem reverse_tail : Strand.reverseStep c (observe src) (some 44) openState 1 60 = revTail := by
  rfl

theorem reverse_start : Strand.invoke (observe src) revTail 0 .reverse 66 = revAll := by
  rfl

theorem start_limit : Strand.reverseStep c (observe src) (some 44) revTail 0 66 = capped := by
  rw [Strand.reverseStep,reverse_start]
  have call : observe src (Strand.ask {revAll with sandbox := 0} 0 .forward 44) =
      ⟨⟨44,44⟩,cache 44 44,3,0,[],none,false,true⟩ := by
    rw [show Strand.ask {revAll with sandbox := 0} 0 .forward 44 =
      ⟨0,.forward,44,0,0,cache 66 66,2⟩ from rfl]
    rfl
  rw [Strand.adjust,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  rw [show (some 44).getD 0 = (44 : Nat) from rfl]
  have base : c.base = 0 := rfl
  simp only [Strand.inputLimit,Strand.invoke,base,call]
  rfl

theorem last_issue : Strand.forwardStep (observe src) capped 1 44 = finished := by
  have call : observe src (Strand.ask capped 1 .forward 44) =
      ⟨⟨44,40⟩,cache 44 40,4,0,[],none,false,true⟩ := by
    rw [show Strand.ask capped 1 .forward 44 = ⟨1,.forward,44,3,0,cache 66 60,3⟩ from rfl]
    rfl
  simp only [Strand.forwardStep,Strand.invoke,call]
  rfl

theorem path : Strand.walk c [{},{}] (some 44) 60 (observe src) = finished := by
  rw [Strand.walk]
  rw [if_neg (by decide),if_neg (by decide)]
  change Strand.resume (observe src) 2
    (Strand.descend c (observe src) (some 44) 2 openState 60) = _
  rw [Strand.descend]
  simp only [reverse_tail]
  rw [if_neg (by decide),show revTail.amount.pay = 66 from rfl]
  rw [Strand.descend]
  simp only [start_limit]
  rw [if_neg (by decide),Strand.descend]
  rw [StrandForward.resumed (s:=capped) (by rfl) (i:=0) (budget:=44) (by rfl)]
  change Strand.ascend (observe src) 1 capped 1 44 = _
  rw [Strand.ascend]
  simp only [last_issue]
  rfl

theorem replay : executed = Strand.finish c (observe src) finished := by
  change Strand.finish c (observe src) (Strand.walk c [{},{}] (some 44) 60 (observe src)) = _
  rw [path]

def base := {finished with sandbox := 0}
def checked : Strand.State :=
  {base with sandbox := 3,amount := ⟨44,44⟩,trace := finished.trace ++ [Strand.ask base 0 .valid 44]}
def doneState :=
  {finished with trace := checked.trace ++ [Strand.ask checked 1 .valid 44]}

theorem checked_src : Strand.invoke (observe src) base 0 .valid 44 = checked := by
  have call : observe src (Strand.ask base 0 .valid 44) =
      ⟨⟨44,44⟩,cache 44 44,3,0,[],none,false,true⟩ := by
    rw [show Strand.ask base 0 .valid 44 = ⟨0,.valid,44,0,0,cache 44 44,4⟩ from rfl]
    rfl
  simp only [Strand.invoke,call];rfl

theorem checked_dst : Strand.invoke (observe src) checked 1 .valid 44 = doneState := by
  have call : observe src (Strand.ask checked 1 .valid 44) =
      ⟨⟨44,40⟩,cache 44 40,4,0,[],none,false,true⟩ := by
    rw [show Strand.ask checked 1 .valid 44 = ⟨1,.valid,44,3,0,cache 44 40,5⟩ from rfl]
    rfl
  simp only [Strand.invoke,call];rfl

theorem checked_path : Strand.verify (observe src) 2 base 0 44 = doneState := by
  rw [Strand.verify]
  simp only [checked_src]
  rw [if_neg (by decide),show checked.amount.get = 44 from rfl,Strand.verify]
  simp only [show 0+1 = (1 : Nat) from rfl,checked_dst]
  rfl

theorem complete : executed = Strand.result doneState ⟨44,40⟩ := by
  rw [replay,Strand.finish,if_neg (by decide)]
  rw [show Strand.endpoints finished.steps = some ⟨44,40⟩ from rfl]
  have final : Strand.debug c (observe src) finished 44 = doneState := by
    rw [Strand.debug,if_pos (by rfl),show finished.steps.length = 2 from rfl]
    rw [show {finished with sandbox := c.base,funds := c.base} = base from rfl,checked_path]
    rfl
  simp only [final]

theorem execution : executed.success = true ∧ executed.amount = ⟨44,40⟩ ∧
    executed.sandbox = some 4 ∧ executed.limit = some (0,44) ∧
    executed.trace.map Strand.Request.amount = [60,66,44,44,44,44] ∧
    executed.trace.map Strand.Request.sandbox = [0,1,0,3,0,3] ∧
    executed.trace.map Strand.Request.dir = [.reverse,.reverse,.forward,.forward,.valid,.valid] := by
  rw [complete]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exact_quote : answer source first = quoted := by
  rw [answer,show FlowStrand.single source first = executed from rfl,complete]
  have nil : (Strand.result doneState ⟨44,40⟩).permanent = [] := List.mergeSort_nil
  rw [nil];rfl

theorem engine : FlowFinish.publish 0 (run cfg (market source) ops 0 [0]) =
    ⟨0,⟨44,40⟩,4,[]⟩ := by
  let c := FlowEngine.prepare cfg (market source) (initial 0 [0])
  have h : c.active = [0] := rfl
  have quote : response c 0 = quoted := exact_quote
  have chosen : result c = ⟨[0],[0],some 0,false⟩ := by
    rw [result,h,scan,judge,quote];rfl
  have sel : selected c = some ⟨first,quoted⟩ := by
    refine Option.map_eq_some.mpr ⟨0,by rw [chosen],?_⟩
    simp only [quote]; rfl
  have ans : answers c = [quoted] := by
    simp only [answers,tried,chosen,List.filter_cons,show gate c 0 = true from rfl,
      if_true,List.filter_nil,List.map_cons,List.map_nil,quote]
  have no : overflow (initial 0 [0]) c = false := by rw [overflow,sel];rfl
  have st : stop c = false := by rw [stop,chosen,count,used,ans];rfl
  have z : update ops (initial 0 [0]) c =
      ⟨⟨4,[]⟩,[0],1,0,⟨44,40⟩,[⟨first,quoted⟩]⟩ := by
    rw [update,sel,removed,count,used,ans,chosen];rfl
  rw [run,execute,loop]
  unfold c at no st z
  simp only [show running cfg.terms (initial 0 [0]) = true from rfl,if_true,no,st,z,
    Bool.false_eq_true,if_false]
  rfl

end XRPL.MptEndpointExample
