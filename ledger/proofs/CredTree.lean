import CredStore

/-! Update the shared credential and domain tree when projected data change.
    A missing cell means an absent leaf. A stored cell must decode exactly. -/
namespace XRPL.CredTree
open CredAccess CredStore
open SHAMap (Tree lookup root walk verifyProofPath Blob)

abbrev Scope := Slot → Prop
def Apart (D : Scope) := ∀ i j, D i → D j → address i = address j → i = j

def Corresponds (k : Slot) (value : Option Cell) (bytes : Option Blob) :=
  bytes.bind (decode k) = value ∧ (value = none → bytes = none)

def Linked (D : Scope) (s : State) (t : Tree) :=
  Mutation.canonical t ∧ ∀ k, D k → Corresponds k (cell s k) (lookup (address k) 0 t)

noncomputable def push (s u : State) (t : Tree) (e : Event) (m : Meta) : Tree :=
  if cell u (focus e) = cell s (focus e) then t
  else Mutation.assign (address (focus e)) ((cell u (focus e)).map (encode m)) 0 t

variable {D : Scope} {s u : State} {t : Tree} {e : Event} {m : Meta} {k : Slot}

theorem first (D : Scope) : Linked D initial .empty := by
  refine ⟨Mutation.empty_canonical,fun k _ => ?_⟩
  cases k <;> exact ⟨rfl,fun _ => rfl⟩

theorem canonical (ct : Mutation.canonical t) (s u : State) (e : Event) (m : Meta) :
    Mutation.canonical (push s u t e m) := by
  unfold push
  split
  · exact ct
  · exact Mutation.write_canonical ct _ _

theorem elsewhere {j : SHAMap.Key} (ct : Mutation.canonical t)
    (ne : address (focus e) ≠ j) :
    lookup j 0 (push s u t e m) = lookup j 0 t := by
  unfold push
  split
  · rfl
  · rw [(Mutation.write ct.1 _ _).2,if_neg ne]

theorem next (old : Linked D s t) (sep : Apart D) (covered : D (focus e))
    (done : step s e = some u) (ok : Supported u) (enough : CanWrite m u (focus e)) :
    Linked D u (push s u t e m) := by
  refine ⟨canonical old.1 _ _ _ _, ?_⟩
  intro k mem
  by_cases hit : k = focus e
  · subst k
    unfold push
    split
    · next same => rw [same]; exact old.2 _ covered
    · rw [(Mutation.write old.1.1 _ _).2,if_pos rfl]
      exact ⟨roundtrip ok enough,fun eq => by rw [eq]; rfl⟩
  · have ne : address (focus e) ≠ address k := fun eq => hit (sep _ _ covered mem eq).symm
    rw [elsewhere old.1 ne,frame done hit]
    exact old.2 _ mem

theorem recover (z : Linked D s t) (mem : D k) :
    (verifyProofPath SHAHalf.hash (address k) (root SHAHalf.hash t)
      (walk SHAHalf.hash (address k) 0 t).reverse).bind (decode k) = cell s k := by
  rw [SHAMap.complete]
  exact (z.2 _ mem).1

end XRPL.CredTree
