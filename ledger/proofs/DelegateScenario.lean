import DelegateAccess
import DelegateExample
import CredScenario

/-! The same issuer and subject reach different access decisions when
    revocation moves across a delegated credential acceptance. -/
namespace XRPL.DelegateScenario
open DelegateFlow DelegateExample
open CredScenario (launch install createdState finalState domainState world doc)
open DelegateBook (Event)

def change (x : DelegateSet.Packet) : Event := ⟨x,rules,request,.valid,facts,true⟩
def add := change create
def revise := change update
def revoke := change delete
def rejected : Event := {revoke with facts := {facts with removeDestination := false}}

def delegated : GateDispatch.Request := {request with tx := {request.tx with delegate := some 21}}
def assent : CredBook.Event := {CredScenario.assent with rules := rules,request := delegated}

def issue : Use := .credential launch ⟨100,1,0⟩
def domain : Use := .domain request .valid install ⟨101,2,0⟩
def accept : Use := .credential assent ⟨102,3,0⟩

def begin : Batch := [.send issue,.change add,.send domain,.change revise]
def allow : Batch := begin ++ [.send accept,.change revoke]
def deny : Batch := begin ++ [.change revoke,.send accept]
def retry : Batch := begin ++ [.change rejected,.send accept]
def pending : CredAccess.State := ⟨createdState,domainState⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem opened : admits [] issue = true := by decide
theorem installed : admits [add] domain = true := by decide
theorem before : admits [add,revise] accept = true := by decide
theorem after : DelegateRights.check [add,revise,revoke] (packet accept) = -85 := by decide
theorem blocked : admits [add,revise,revoke] accept = false := by decide
theorem rejected_delete : DelegateBook.kept (DelegateBook.run DelegateBook.empty [add,revise])
    rejected = false ∧ admits [add,revise,rejected] accept = true := by decide

theorem accepted : choose [] allow = [issue,domain,accept] := by
  simp only [allow,begin,List.cons_append,List.nil_append,choose,opened,installed,before,
    List.append_nil,List.nil_append,if_true]

theorem denied : choose [] deny = [issue,domain] := by
  simp only [deny,begin,List.cons_append,List.nil_append,choose,opened,installed,blocked,
    List.append_nil,List.nil_append,if_true,Bool.false_eq_true,if_false]

theorem restored : choose [] retry = [issue,domain,accept] := by
  simp only [retry,begin,List.cons_append,List.nil_append,choose,opened,installed,rejected_delete.2,
    List.append_nil,List.nil_append,if_true]

theorem closed : DelegateBook.run DelegateBook.empty (changes allow) index = none ∧
    DelegateBook.run DelegateBook.empty (changes deny) index = none := by decide

theorem took : CredBook.step createdState assent = some finalState := by
  have out : CredBook.runOne createdState assent =
      .posted ⟨0,some CredExample.accepted,some (84,none),some (42,none)⟩ := by
    rw [CredBook.runOne,if_neg (by decide)]
    change CredCleanup.post (some CredExample.pending) (CredActions.execute CredExample.accept
      (some CredExample.pending) (CredDispatch.facts rules CredExample.facts))
      CredExample.facts CredExample.route = _
    have cfg : CredDispatch.facts rules CredExample.facts = CredExample.facts := by decide
    rw [cfg,CredExample.transferred]
    have ok := CredExample.ordinary
    exact CredCleanup.success rfl ok.1 (by decide) ok.2.2.2.2.1 ok.2.2.2.2.2.1 ok.2.2.2.2.2.2
  rw [CredBook.step,out]
  rfl

theorem outcomes :
    CredAccess.run CredAccess.initial (actions allow) = some world ∧
    CredAccess.run CredAccess.initial (actions deny) = some pending ∧
    CredAccess.run CredAccess.initial (actions retry) = some world := by
  have first : CredAccess.step CredAccess.initial (.credential launch) =
      some ⟨createdState,CredDomainBook.initial⟩ := by
    simp [CredAccess.step,CredAccess.initial,CredScenario.issued]
  have ok (xs : Batch) (h : choose [] xs = [issue,domain,accept]) :
      CredAccess.run CredAccess.initial (actions xs) = some world := by
    unfold actions items
    rw [h]
    change (CredAccess.step CredAccess.initial (.credential launch)).bind _ = _
    rw [first,Option.some_bind]
    change (CredAccess.step pending (.credential assent)).bind _ = _
    rw [CredAccess.step,show pending.credentials = createdState from rfl,took]
    rfl
  refine ⟨ok _ accepted,?_,ok _ restored⟩
  unfold actions items
  rw [denied]
  change (CredAccess.step CredAccess.initial (.credential launch)).bind _ = _
  rw [first]
  rfl

theorem decision :
    CredAccess.access world 1010 doc 42 = 0 ∧ CredAccess.access pending 1010 doc 42 = 139 := by
  refine ⟨CredScenario.at_expiry.1,?_⟩
  have key : pending.domains.rows doc = some CredScenario.domainRow := CredScenario.installed
  simp only [CredAccess.access,CredAccess.view,CredDomainPolicy.view,key]
  change DomainAdmission.applyCode (CredDomainPolicy.view createdState.rows 1010
    (some CredScenario.domainRow)) 42 = 139
  decide


end XRPL.DelegateScenario
