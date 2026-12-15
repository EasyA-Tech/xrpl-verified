import OfferStore
import OfferVectors

/-! The two examples share their symbols: a member of a permissioned
    domain enters both books and then withdraws the order. -/
namespace XRPL.OfferTrace
open OfferCall OfferBook OfferDemo
open OfferState (empty)
open OfferStore (recover save)
open DirectoryBook (project)
open SHAMap (Tree)

def stamp : OfferStore.Stamp := fun _ => (103,4)
def first (t : Tree) := [Event.create (submit t)]
def both (t : Tree) := first t ++ [Event.cancel (revoke t)]
noncomputable def entered (t : Tree) := save [slot] stamp empty .empty (first t)
noncomputable def ended (t : Tree) := save [slot] stamp empty .empty (both t)

set_option maxRecDepth 8192
set_option maxHeartbeats 180000
variable {t : Tree}

theorem numeric : OfferCodec.Input (submit t) := by
  have fit : CredScenario.doc < 256^32 := by
    rw [OfferVectors.domain_key]
    exact CredDomainKeys.bounded _
  have h := OfferVectors.memberValid
  refine ⟨?_,?_,?_,fit,?_,?_,fun _ => ?_,h.2.1,h.2.2.1,?_⟩
  · change 12 < 256^4; decide
  · change 1200 < 256^4; decide
  · change 42 < 256^20; decide
  · change 0 < 256^8; decide
  · change 0 < 256^8; decide
  · change 0 < 256^8; decide
  · change quality < 2^64; decide

theorem widths : OfferStore.Width stamp (first t) ∧ OfferStore.Width stamp (both t) := by
  have w (a : Event) : OfferCodec.Words (stamp a) := by unfold OfferCodec.Words stamp; decide
  have x : OfferCodec.Bounded (.create (submit t)) := ⟨numeric,by change ∀ y ∈ ([] : List OfferEdit.Edit), _; simp⟩
  have start : OfferStore.Width stamp (first t) := by
    intro a h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨x,w _⟩
  refine ⟨start,?_⟩
  intro a h
  rcases List.mem_append.mp h with hit|hit
  · exact start _ hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨trivial,w _⟩

theorem coverage : OfferStore.Covers scope [slot] := fun _ => List.mem_singleton

theorem checks (sep : Separate) :
    OfferChain.Valid scope empty (first t) ∧ OfferChain.Valid scope empty (both t) := by
  have ok := early (t := t) sep
  have input : OfferChain.Inputs scope empty (.create (submit t)) := by
    refine ⟨ok.1,?_⟩
    intro e h
    obtain ⟨a,b,c,d,_⟩ := ok.2 e h
    exact ⟨a,b,c,d⟩
  have zero : OfferChain.Inputs scope book (.cancel (revoke t)) := by
    refine ⟨rfl,?_⟩
    intro e h
    rw [put] at h
    cases h
  exact ⟨⟨input,trivial⟩,⟨input,by rw [issued]; exact ⟨zero,trivial⟩⟩⟩

theorem execution (sep : Separate) :
    ∃ b u, OfferProof.Completed scope (first t) b ∧ OfferProof.Completed scope (both t) u := by
  obtain ⟨b,u,one,two,_⟩ := OfferWitness.cycle (t := t) sep
  refine ⟨b,u,⟨(checks sep).1,?_⟩,⟨(checks sep).2,?_⟩⟩
  · rw [first,OfferChain.replay,one]
    rfl
  · change OfferChain.replay empty _ [.create (submit t),.cancel (revoke t)] = _
    rw [OfferChain.replay,one,Option.some_bind,issued,OfferChain.replay,two]
    rfl

theorem lifecycle (sep : Separate) :
    Mutation.canonical (entered t) ∧ Mutation.canonical (ended t) ∧
    recover (entered t) slot = some value ∧
    SHAMap.lookup (OfferIndex.digest slot) 0 (ended t) = none ∧
    recover (ended t) slot = none ∧
    ∃ b u, OfferProof.Completed scope (first t) b ∧ OfferProof.Completed scope (both t) u ∧
      (∀ p, OfferIndex.number slot ∈ project b p ↔
        p = .owner 42 0 ∨ p = .book primary 0 ∨ p = .book secondary 0) ∧
      ∀ p, OfferIndex.number slot ∉ project u p := by
  obtain ⟨b,u,a,g⟩ := execution (t := t) sep
  have x := OfferStore.completed a coverage widths.1
  have y := OfferStore.completed g coverage widths.2
  have earlyRun : run empty (first t) = book := issued
  have lateRun : run empty (both t) = step book (.cancel (revoke t)) := by
    simp only [run,both,first,List.foldl_append,List.foldl_cons,List.foldl_nil,issued]
  have mem : scope.keys slot := rfl
  have present : (run empty (first t)).orders slot = some value := by
    rw [earlyRun]; exact (full sep).1
  have absent : (run empty (both t)).orders slot = none := by
    rw [lateRun]; exact (later sep).1
  refine ⟨x.1,y.1,(OfferStore.recovered x mem).trans present,(OfferStore.vacant y mem).mpr absent,
    (OfferStore.recovered y mem).trans absent,b,u,a,g,?_,?_⟩
  · rw [(OfferProof.facts a).2.2.2,earlyRun]
    exact (full sep).2
  rw [(OfferProof.facts g).2.2.2,lateRun]
  exact (later sep).2

theorem combined (distinct : DelegateDemo.Separate) (sep : Separate) :
    ∃ t, DelegateJoint.replay DelegateDemo.stamp DelegateJoint.initial DelegateScenario.allow =
        some (⟨CredScenario.world,t⟩,[DelegateScenario.issue,DelegateScenario.domain,DelegateScenario.accept]) ∧
      DelegateAccess.Qualified DelegateScenario.allow CredScenario.world 1010 CredScenario.doc 42 ∧
      recover (entered t) slot = some OfferVectors.member.order ∧
      recover (ended t) slot = none ∧
      code empty (delayed t) = 148 ∧ step empty (.create (delayed t)) = empty := by
  obtain ⟨t,r,ok,_,_,_,_,_,_⟩ := access_order distinct sep
  obtain ⟨_,_,enteredOK,_,endedOK,_⟩ := lifecycle (t := t) sep
  exact ⟨t,r,ok,enteredOK,endedOK,declined,late_unchanged⟩


end XRPL.OfferTrace
