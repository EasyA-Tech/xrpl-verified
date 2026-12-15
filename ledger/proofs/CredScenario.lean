import CredProof
import CredExample
import CredDomainExamples

/-! Credential for subject 42 issued by 84. A separate owner 7 creates the
    permissioned domain. The domain key is the actual modeled hash expression. -/
namespace XRPL.CredScenario
open CredAccess CredBuild CredStore CredProof CredExample

def ruleItem : DomainCredentials.Credential := (84,[65])
def settings : CredDomain.Packet := ⟨7,0,some 19,none,[ruleItem]⟩
def install : CredDomainBook.Event :=
  ⟨.set settings (fun _ => true),CredDomainExamples.rules,CredDomainExamples.funds,true⟩
def doc := CredDomainBook.target install
def domainRow : CredDomain.Row := ⟨7,19,[ruleItem],4,none⟩

def call (x : CredActions.Packet) (c := 1000) : CredBook.Event :=
  ⟨x,rules,request,.valid,{facts with close := c},facts,route⟩
def launch := call create
def assent := call accept
def late := call accept 1011
def badAgain : CredBook.Event := {late with again := {facts with removeSubject := false}}

def timeline : Items :=
  [(.credential launch,⟨100,1,0⟩),(.domain install,⟨101,2,0⟩),(.credential assent,⟨102,3,0⟩)]
def createdState : CredBook.State :=
  CredBook.write CredBook.initial launch ⟨0,some pending,none,some (84,none)⟩
def finalState : CredBook.State :=
  CredBook.write createdState assent ⟨0,some accepted,some (84,none),some (42,none)⟩
def domainState := CredDomainBook.step CredDomainBook.initial install
def world : State := ⟨finalState,domainState⟩
def scope : CredTree.Scope := fun k => k = .inl index ∨ k = .inr doc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem installed : domainState.rows doc = some domainRow := by
  have yes : CredDomainBook.retained CredDomainBook.initial install = true := by decide
  rw [domainState,doc,(CredDomainBook.selected yes).1]
  change some (CredDomain.fresh settings (CredDomainBook.observed install) 4) = some domainRow
  simp [CredDomain.fresh,settings,CredDomainExamples.single,domainRow]
  rfl

theorem issued : CredBook.step CredBook.initial launch = some createdState := by
  have out : CredBook.runOne CredBook.initial launch =
      .posted ⟨0,some pending,none,some (84,none)⟩ := by
    rw [CredBook.runOne,if_neg (by decide)]
    change CredCleanup.post none (CredActions.execute create none
      (CredDispatch.facts rules facts)) facts route = _
    rw [configured,created]
    exact CredCleanup.success rfl ordinary.1 (by decide) ordinary.2.2.2.2.1
      ordinary.2.2.2.2.2.1 ordinary.2.2.2.2.2.2
  rw [CredBook.step,out]
  rfl

theorem took : CredBook.step createdState assent = some finalState := by
  have out : CredBook.runOne createdState assent =
      .posted ⟨0,some accepted,some (84,none),some (42,none)⟩ := by
    rw [CredBook.runOne,if_neg (by decide)]
    change CredCleanup.post (some pending) (CredActions.execute accept (some pending)
      (CredDispatch.facts rules facts)) facts route = _
    rw [configured,transferred]
    exact CredCleanup.success rfl ordinary.1 (by decide) ordinary.2.2.2.2.1
      ordinary.2.2.2.2.2.1 ordinary.2.2.2.2.2.2
  rw [CredBook.step,out]
  rfl

theorem delayed : CredBook.runOne createdState late = .posted ⟨148,none,some (84,none),none⟩ := by
  rw [CredBook.runOne,if_neg (by decide)]
  exact cleanup

theorem uncertain : CredBook.step createdState badAgain = none := by
  rw [CredBook.unresolved,CredBook.runOne,if_neg (by decide)]
  change CredCleanup.post (some pending) (CredActions.execute accept (some pending)
    {facts with close := 1011}) {facts with removeSubject := false} route = _
  rw [accept_boundary.2.1,CredCleanup.expiry_replay ordinary rfl rfl]
  rfl

theorem reached : run initial (actions timeline) = some world := by
  change (step initial (.credential launch)).bind _ = _
  have one : step initial (.credential launch) = some ⟨createdState,CredDomainBook.initial⟩ := by
    simp [step,initial,issued]
  rw [one, Option.some_bind]
  change (step ⟨createdState,domainState⟩ (.credential assent)).bind _ = _
  rw [step,took]
  rfl

theorem inputs : Valid scope timeline := by
  have vi : CredBounds.Input (.credential launch) := by
    simp [CredBounds.Input,CredEncoding.FitsInput,launch,call,create,CredDispatch.facts,facts]
  have va : CredBounds.Input (.credential assent) := by
    simp [CredBounds.Input,CredEncoding.FitsInput,assent,call,accept,CredDispatch.facts,facts]
  have vd : CredBounds.Input (.domain install) := by
    intro x get act
    cases act
    decide
  intro z hz
  simp only [timeline,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨.inl rfl,vi,by unfold CredBounds.Words; decide⟩
  · exact ⟨.inr rfl,vd,by unfold CredBounds.Words; decide⟩
  · exact ⟨.inl rfl,va,by unfold CredBounds.Words; decide⟩

theorem separation (distinct : address (.inl index) ≠ address (.inr doc)) :
    CredTree.Apart scope := by
  intro i j a b same
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · rfl
  · exact (distinct same).elim
  · exact (distinct same.symm).elim
  · rfl

theorem covered : Covered scope world doc 42 := by
  refine ⟨.inr rfl,?_⟩
  intro r h req hr
  change domainState.rows doc = some r at h
  rw [installed] at h
  cases h
  have : req = (84,[65]) := List.mem_singleton.mp hr
  subst req
  exact .inl rfl

theorem at_expiry : access world 1010 doc 42 = 0 ∧ access world 1011 doc 42 = 148 := by
  have key : world.domains.rows doc = some domainRow := installed
  simp only [access,view,CredDomainPolicy.view,key]
  change DomainAdmission.applyCode (CredDomainPolicy.view finalState.rows 1010 (some domainRow)) 42 = 0 ∧
    DomainAdmission.applyCode (CredDomainPolicy.view finalState.rows 1011 (some domainRow)) 42 = 148
  decide

theorem tree (distinct : address (.inl index) ≠ address (.inr doc)) :
    ∃ t, save initial .empty timeline = some (world,t) ∧ Mutation.canonical t ∧
      DomainAdmission.applyCode (read t 1010 doc) 42 = 0 ∧
      DomainAdmission.applyCode (read t 1011 doc) 42 = 148 ∧
      CredGrant.Explained (actions timeline) world 1010 doc 42 := by
  have proj := projection initial .empty timeline
  rw [reached] at proj
  cases h : save initial .empty timeline with
  | none => rw [h] at proj; contradiction
  | some result =>
    obtain ⟨s,t⟩ := result
    rw [h] at proj
    cases proj
    obtain ⟨z,_⟩ := finished (separation distinct) inputs h
    exact ⟨t,rfl,z.1,(same_code z covered).trans at_expiry.1,
      (same_code z covered).trans at_expiry.2,
      (CredGrant.exact (ready inputs) reached (by decide)).mp at_expiry.1⟩

end XRPL.CredScenario
