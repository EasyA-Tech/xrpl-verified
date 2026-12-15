import MapWalk
import DirectoryProof

/-! Membership and the first strict successor in an open key interval. -/
namespace XRPL.MapKeys
open SHAMap (Tree Key Blob lookup walk verifyProofPath root)
open MapWalk (keys)
open CredDomainKeys (unsigned)
open Mutation (canonical)
open DirectoryBookCheck (key)

def successor (t : Tree) (lo hi : Nat) :=
  (keys t).find? (fun i => decide (lo < i ∧ i < hi))

noncomputable def read (t : Tree) (i : Nat) :=
  verifyProofPath SHAHalf.hash (key i) (root SHAHalf.hash t)
    (walk SHAHalf.hash (key i) 0 t).reverse

variable {t : Tree} {i j lo hi : Nat} {k : Key} {v : Blob}

theorem values (ok : canonical t) :
    i ∈ keys t ↔ ∃ k v, lookup k 0 t = some v ∧ unsigned k = i := by
  simp only [keys,List.mem_map,MapWalk.leaf ok.1.1]
  constructor
  · rintro ⟨u,⟨w,h⟩,e⟩
    exact ⟨u,w,h,e⟩
  · rintro ⟨u,w,h,e⟩
    exact ⟨u,⟨w,h⟩,e⟩

theorem digest (ok : canonical t) :
    unsigned k ∈ keys t ↔ ∃ v, lookup k 0 t = some v := by
  rw [values ok]
  constructor
  · rintro ⟨u,v,h,e⟩
    rw [CredDomainKeys.unsigned_injective e] at h
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨k,v,h,rfl⟩

theorem exact (ok : canonical t) : i ∈ keys t ↔ i < 256^32 ∧ (read t i).isSome = true := by
  rw [read,SHAMap.complete,Option.isSome_iff_exists]
  constructor
  · intro hit
    obtain ⟨u,w,h,rfl⟩ := (values ok).mp hit
    rw [show key (unsigned u) = u from CredStore.from_digest u]
    exact ⟨CredDomainKeys.bounded u,w,h⟩
  · rintro ⟨fit,hit⟩
    have mem := (digest ok (k := key i)).mpr hit
    rwa [DirectoryBookCheck.unsigned fit] at mem

theorem first (ok : canonical t) (hit : successor t lo hi = some i) :
    lo < i ∧ i < hi ∧ i ∈ keys t ∧ ∀ j ∈ keys t, lo < j → j < hi → i ≤ j := by
  obtain ⟨yes,xs,ys,e,prior⟩ := List.find?_eq_some_iff_append.mp hit
  obtain ⟨left,right⟩ := of_decide_eq_true yes
  have ordered := MapWalk.sorted ok
  rw [e,List.pairwise_append,List.pairwise_cons] at ordered
  rw [e]
  refine ⟨left,right,List.mem_append_right _ List.mem_cons_self,?_⟩
  intro j mem a b
  rcases List.mem_append.mp mem with h|h
  · have no := prior _ h
    simp [a,b] at no
  rcases List.mem_cons.mp h with rfl|h
  · exact Nat.le_refl _
  exact Nat.le_of_lt (ordered.2.1.1 j h)

theorem absent : successor t lo hi = none ↔
    ∀ i ∈ keys t, lo < i → i < hi → False := by
  simp [successor,List.find?_eq_none]

theorem present (ok : canonical t) :
    successor t lo hi = some i ↔
      lo < i ∧ i < hi ∧ i ∈ keys t ∧ ∀ j ∈ keys t, lo < j → j < hi → i ≤ j := by
  refine ⟨first ok,?_⟩
  rintro ⟨l,h,m,least⟩
  cases e : successor t lo hi with
  | none => exact (absent.mp e i m l h).elim
  | some j =>
    obtain ⟨x,y,z,min⟩ := first ok e
    rw [Nat.le_antisymm (min i m l h) (least j z x y)]

end XRPL.MapKeys
