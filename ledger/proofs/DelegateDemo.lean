import DelegateProof
import DelegateScenario

/-! Instantiate the single-tree simulation for both revocation orders. -/
namespace XRPL.DelegateDemo
open DelegateFlow DelegateJoint DelegateScenario
open CredScenario (world doc scope)
open DelegateExample (index)

def Separate :=
  CredStore.address (.inl CredExample.index) ≠ CredStore.address (.inr doc) ∧
  DelegateTree.address index ≠ CredStore.address (.inl CredExample.index) ∧
  DelegateTree.address index ≠ CredStore.address (.inr doc)

def space (h : Separate) : Space where
  delegates := fun k => k = index
  access := scope
  left := fun _ _ x y _ => x.trans y.symm
  right := CredScenario.separation h.1
  apart := by
    intro i j x y
    subst i
    rcases y with rfl|rfl
    · exact h.2.1
    exact h.2.2

def stamp : Stamp := fun e =>
  if e.x.permissions = DelegateExample.create.permissions then ⟨90210,0x123,0⟩ else ⟨90211,0x124,0⟩

variable {h : Separate}

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem issue_ok : Fine (space h) stamp (.send issue) := by
  refine ⟨fun d sent => by contradiction,?_⟩
  intro a m eq
  cases eq
  exact CredScenario.inputs _ List.mem_cons_self

theorem domain_ok : Fine (space h) stamp (.send domain) := by
  refine ⟨fun d sent => by contradiction,?_⟩
  intro a m eq
  cases eq
  exact CredScenario.inputs _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem accept_ok : Fine (space h) stamp (.send accept) := by
  refine ⟨?_,?_⟩
  · intro d sent
    change some 21 = some d at sent
    cases sent
    rfl
  intro a m eq
  cases eq
  refine ⟨.inl rfl,?_,by unfold CredBounds.Words; decide⟩
  simp [CredBounds.Input,CredEncoding.FitsInput,assent,CredScenario.assent,CredScenario.call,
    CredExample.accept,CredDispatch.facts,CredExample.facts]

theorem changes_ok : Fine (space h) stamp (.change add) ∧
    Fine (space h) stamp (.change revise) ∧ Fine (space h) stamp (.change revoke) := by
  simp only [Fine,DelegateEncoding.FitsEvent,DelegateKey.Fits,CredBounds.Words]
  exact ⟨⟨rfl,by decide,by decide⟩,⟨rfl,by decide,by decide⟩,⟨rfl,by decide,by decide⟩⟩

theorem bounded : Bounded (space h) stamp allow ∧ Bounded (space h) stamp deny := by
  simp only [Bounded,allow,deny,begin,List.forall_mem_append,List.forall_mem_cons]
  have nil : ∀ x ∈ ([] : Batch), Fine (space h) stamp x := by simp
  have g := changes_ok (h := h)
  exact ⟨⟨⟨issue_ok,g.1,domain_ok,g.2.1,nil⟩,accept_ok,g.2.2,nil⟩,
    ⟨⟨issue_ok,g.1,domain_ok,g.2.1,nil⟩,g.2.2,accept_ok,nil⟩⟩

theorem pending_cover : CredProof.Covered scope pending doc 42 :=
  CredScenario.covered

theorem order (sep : Separate) :
    ∃ t u,
      replay stamp initial allow = some (⟨world,t⟩,[issue,domain,accept]) ∧
      replay stamp initial deny = some (⟨pending,u⟩,[issue,domain]) ∧
      Mutation.canonical t ∧ Mutation.canonical u ∧
      SHAMap.lookup (DelegateTree.address index) 0 t = none ∧
      SHAMap.lookup (DelegateTree.address index) 0 u = none ∧
      DomainAdmission.applyCode (CredProof.read t 1010 doc) 42 = 0 ∧
      DomainAdmission.applyCode (CredProof.read u 1010 doc) 42 = 139 ∧
      DelegateAccess.Qualified allow world 1010 doc 42 := by
  obtain ⟨ok,no⟩ := bounded (h := sep)
  obtain ⟨t,a,z⟩ := DelegateProof.realized ok outcomes.1
  obtain ⟨u,b,y⟩ := DelegateProof.realized no outcomes.2.1
  rw [accepted] at a
  rw [DelegateScenario.denied] at b
  exact ⟨t,u,a,b,z.1.1,y.1.1,(z.1.2 _ rfl).2 closed.1,(y.1.2 _ rfl).2 closed.2,
    (CredProof.same_code z.2.1 CredScenario.covered).trans decision.1,
    (CredProof.same_code y.2.1 pending_cover).trans decision.2,
    (DelegateAccess.access_iff (CredBuild.ready (DelegateProof.inputs ok))
      outcomes.1 (by decide)).mp decision.1⟩


end XRPL.DelegateDemo
