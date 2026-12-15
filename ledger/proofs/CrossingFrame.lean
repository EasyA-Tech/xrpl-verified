import CrossingErase
import CrossingDecision

/-! Receipt and directory changes for the two independent sandboxes
    after an ordinary reply from the paths engine. -/
namespace XRPL.CrossingFrame
open CrossingErase
open OfferState (State Scope Sound)
open OfferCancel (Key)
open OfferIndex (number)
open DirectoryBook (Table project)
open OfferChain (Matches flow)
open Crossing (Math Facts Reply Plan run drops input plan)

def chain (s : State) (b : Table) (ks : List Key) := flow s b (edits ks)

def Applied (D : Scope) (s : State) (b : Table) (ks : List Key) :=
  let endState := finish s ks
  Sound D endState ∧ OfferEdit.Shrinks endState s ∧ Matches endState (chain s b ks) ∧
  (∀ k, endState.orders k = if k ∈ ks then none else s.orders k) ∧
  ∀ k, D.keys k → ∀ p, number k ∈ project (chain s b ks) p ↔ k ∉ ks ∧ number k ∈ project b p

def Side (flag : Bool) (s t : State) := if flag then s else t

variable {s t : State} {D : Scope} {ks : List Key} {k : Key} {b c : Table}
  {r : Activation.Rules} {x : OfferCreate.Packet} {m : Math} {f : Facts} {p : Plan} {z : Reply}

theorem applied (ok : Sound D s) (link : Matches s b) (cover : Covered D ks) :
    Applied D s b ks := by
  have check := ready (s := s) cover
  obtain ⟨valid,smaller⟩ := OfferEdit.history ok check
  have match' := OfferChain.edits_match ok link check
  refine ⟨valid,smaller,match',last s ks,?_⟩
  intro k h a
  rw [show project (chain s b ks) = (finish s ks).pages from match'.2,link.2,
    ((show Sound D (finish s ks) from valid).2 k h).2 a,(ok.2 k h).2 a,last]
  by_cases hit : k ∈ ks <;> simp [hit]

theorem success_iff (cover : Covered D ks) (mem : D.keys k) :
    number k ∈ (successful s ks).map number ↔ k ∈ ks ∧ (s.orders k).isSome = true := by
  rw [← membership]
  constructor
  · intro hit
    obtain ⟨i,h,eq⟩ := List.mem_map.mp hit
    exact (D.apart _ _ (cover i ((membership _ _ i).mp h).1) mem eq) ▸ h
  exact List.mem_map_of_mem

theorem successful_ids (ok : Sound D s) (other : Sound D t) (cover : Covered D ks)
    (started : plan r x m f = .ok p) (reply : f.response = some z)
    (outcome : z.removable = observe s t ks) (flag : Bool) :
    drops (run r x m f) flag = (successful (Side flag s t) ks).map number := by
  have clean : CrossingCleanup.Normal z.removable := outcome.symm ▸ normal s t ks
  rw [CrossingCleanup.drops_eq started reply clean,outcome,observed ok other cover]
  rfl

theorem both (ok : Sound D s) (other : Sound D t) (cover : Covered D ks)
    (primary : Matches s b) (cancel : Matches t c)
    (started : plan r x m f = .ok p) (reply : f.response = some z)
    (outcome : z.removable = observe s t ks) :
    Applied D s b ks ∧ Applied D t c ks ∧ (run r x m f).targets = ks.map number ∧
    ∀ flag, (drops (run r x m f) flag).Nodup ∧
      ∀ k, D.keys k → (number k ∈ drops (run r x m f) flag ↔
        k ∈ ks ∧ ((Side flag s t).orders k).isSome = true) := by
  refine ⟨applied ok primary cover,applied other cancel cover,?_,?_⟩
  · rw [CrossingCleanup.targets started reply,outcome,targets]
  intro flag
  rw [successful_ids ok other cover started reply outcome]
  exact ⟨ids cover _,fun _ h => success_iff cover h⟩

theorem not_called (no : (∃ c, plan r x m f = .error c) ∨ f.response = none) :
    (run r x m f).attempts = [] ∧ (run r x m f).targets = [] ∧
    ∀ side, drops (run r x m f) side = [] := by
  rcases no with ⟨c,h⟩|h
  · simp [run,h,drops]
  cases g : plan r x m f <;> simp [run,g,Crossing.invoke,h,drops]

end XRPL.CrossingFrame
