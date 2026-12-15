import CrossingCleanup
import OfferChain

/-! Each supplied candidate key causes another lookup, including repeated
    keys. An earlier removal is visible to later calls on that side. -/
namespace XRPL.CrossingErase
open OfferState (State Scope Sound)
open OfferCancel (Key)
open OfferEdit (Edit drop)
open OfferIndex (number)
open Crossing (Removal Stale)
open CrossingCleanup (accepted Normal regular)

def Covered (D : Scope) (ks : List Key) := ∀ k ∈ ks, D.keys k
def edits (ks : List Key) := ks.map Edit.remove
def finish (s : State) (ks : List Key) := OfferEdit.run s (edits ks)
def status (s : State) (k : Key) : Removal :=
  if (s.orders k).isSome then .code (OfferCall.remove s k).code else .absent

def observe (s t : State) : List Key → List Stale
  | [] => []
  | k::ks => ⟨number k,status s k,status t k⟩ :: observe (drop s k) (drop t k) ks

def successful (s : State) : List Key → List Key
  | [] => []
  | k::ks =>
    let rest := successful (drop s k) ks
    if (s.orders k).isSome then k::rest else rest

variable {s t : State} {D : Scope} {ks : List Key} {k j : Key}

theorem ready (cover : Covered D ks) : OfferEdit.Ready D s (edits ks) := by
  induction ks generalizing s with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp cover
    exact ⟨a,ih b⟩

theorem first (s : State) (k : Key) (ks : List Key) : finish s (k::ks) = finish (drop s k) ks := rfl

theorem lookup (s : State) (k j : Key) :
    (drop s k).orders j = if j = k then none else s.orders j := by
  cases h : s.orders k with
  | none => by_cases e : j = k <;> simp [drop,h,e]
  | some o => simp [drop,h,OfferState.erase]

theorem last (s : State) (ks : List Key) (j : Key) :
    (finish s ks).orders j = if j ∈ ks then none else s.orders j := by
  induction ks generalizing s with
  | nil => simp [finish,OfferEdit.run,edits]
  | cons k ks ih =>
    rw [first,ih,lookup]
    by_cases eq : j = k <;> by_cases h : j ∈ ks <;> simp [eq,h]

theorem target (ok : Sound D s) (mem : D.keys k) :
    status s k = if (s.orders k).isSome then .code 0 else .absent := by
  have good : (OfferCall.remove s k).code = 0 :=
    OfferCancel.delete_iff.mpr (OfferCall.removable ok mem)
  rw [status,good]

theorem targets (s t : State) (ks : List Key) :
    (observe s t ks).map Stale.index = ks.map number := by
  induction ks generalizing s t with
  | nil => rfl
  | cons k ks ih => rw [observe,List.map_cons,List.map_cons,ih]

theorem normal (s t : State) (ks : List Key) : Normal (observe s t ks) := by
  induction ks generalizing s t with
  | nil => simp [observe,Normal]
  | cons k ks ih =>
    rw [observe,Normal,List.forall_mem_cons]
    refine ⟨?_,ih _ _⟩
    simp only [status]
    (repeat' split) <;> exact ⟨rfl,rfl⟩

theorem observed (a : Sound D s) (b : Sound D t) (ok : Covered D ks) (side : Bool) :
    (observe s t ks).filterMap (accepted side) =
      (successful (if side then s else t) ks).map number := by
  induction ks generalizing s t with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨mem,cov⟩ := List.forall_mem_cons.mp ok
    have rest := ih (OfferEdit.drop_ok a mem) (OfferEdit.drop_ok b mem) cov
    rw [observe,List.filterMap_cons,rest,target a mem,target b mem]
    cases side <;> cases x : (s.orders k).isSome <;> cases y : (t.orders k).isSome <;>
      simp [accepted,successful,x,y]

theorem membership (s : State) (ks : List Key) (j : Key) :
    j ∈ successful s ks ↔ j ∈ ks ∧ (s.orders j).isSome = true := by
  induction ks generalizing s with
  | nil => simp [successful]
  | cons k ks ih =>
    by_cases eq : j = k
    · subst j
      cases h : (s.orders k).isSome <;> simp [successful,ih,lookup,h]
    cases h : (s.orders k).isSome <;> simp [successful,ih,lookup,h,eq]

theorem once (s : State) (ks : List Key) : (successful s ks).Nodup := by
  induction ks generalizing s with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    rw [successful]
    split
    · rw [List.nodup_cons]
      exact ⟨by simp [membership,OfferEdit.cleared],ih _⟩
    exact ih _

theorem ids (cover : Covered D ks) (s : State) :
    ((successful s ks).map number).Nodup := by
  induction ks generalizing s with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp cover
    rw [successful]
    split
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih b _⟩
      intro h
      obtain ⟨i,hit,same⟩ := List.mem_map.mp h
      obtain ⟨mem,live⟩ := (membership _ _ _).mp hit
      have eq := D.apart _ _ (b _ mem) a same
      rw [eq,OfferEdit.cleared] at live
      exact Bool.false_ne_true live
    exact ih b _

end XRPL.CrossingErase
