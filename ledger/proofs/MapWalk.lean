import MapOrder

/-! Enumerate leaves in branch order. No sort, deduplication or
    supplied key index is needed for a correctly laid out tree. -/
namespace XRPL.MapWalk
open SHAMap (Tree Key Branch lookup selectBranch)
open CredDomainKeys (unsigned)
open Mutation (Region layout shared canonical)

def leaves : Tree → List Key
  | .empty => []
  | .leaf _ k => [k]
  | .inner c => (List.finRange 16).flatMap (fun i => leaves (c i))

def keys (t : Tree) := (leaves t).map unsigned

variable {P : Region} {d : Nat} {t : Tree} {k : Key} {i : Nat}

theorem branches : (List.finRange 16).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_finRange,List.getElem_finRange]
  exact lt

theorem member (i : Branch) : i ∈ List.finRange 16 :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem leaf (valid : layout P d t) :
    k ∈ leaves t ↔ ∃ v, lookup k d t = some v := by
  induction t generalizing P d with
  | empty => simp [leaves,lookup]
  | leaf v l => by_cases e : k = l <;> simp [leaves,lookup,e,Ne.symm,eq_comm]
  | inner c ih =>
    rw [leaves,List.mem_flatMap]
    have ok := valid
    rw [layout] at ok
    constructor
    · rintro ⟨j,_,mem⟩
      obtain ⟨v,hit⟩ := (ih j (ok.2 _)).mp mem
      exact ⟨v,Mutation.lift_child valid hit⟩
    · rintro ⟨v,hit⟩
      rw [lookup,if_pos ok.1] at hit
      exact ⟨selectBranch k d,member _,(ih _ (ok.2 _)).mpr ⟨v,hit⟩⟩

theorem region (valid : layout P d t) (mem : k ∈ leaves t) : P k := by
  obtain ⟨_,h⟩ := (leaf valid).mp mem
  exact Mutation.lookup_region valid h

theorem traversal (valid : layout P d t) (common : shared P d) :
    (leaves t).Pairwise (fun a b => unsigned a < unsigned b) := by
  induction t generalizing P d with
  | empty => exact .nil
  | leaf => exact List.pairwise_singleton _ _
  | inner c ih =>
    rw [layout] at valid
    rw [leaves,List.pairwise_flatMap]
    refine ⟨fun j _ => ih j (valid.2 j) (Mutation.shared_child common j),branches.imp ?_⟩
    intro j l lt a ha b hb
    obtain ⟨x,left⟩ := region (valid.2 j) ha
    obtain ⟨y,right⟩ := region (valid.2 l) hb
    apply MapOrder.branch valid.1 (common _ _ x y)
    rw [left,right]
    exact lt

theorem sorted (ok : canonical t) : (keys t).Pairwise (· < ·) :=
  List.pairwise_map.mpr (traversal ok.1.1 (fun _ _ _ _ _ h => by omega))

theorem nodup (ok : canonical t) : (keys t).Nodup := (sorted ok).imp Nat.ne_of_lt

end XRPL.MapWalk
