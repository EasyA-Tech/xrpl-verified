import DirectoryLinks

/-! Removal preserves page order and erases exactly the requested entry.
    A newly emptied non-root page is unlinked, including in sparse chains. -/
namespace XRPL.DirectoryShrink
open DirectoryChain
open DirectoryLinks (linked)
variable {s t : State} {p q i j : Nat} {keep : Bool}

theorem cut_valid (ok : Valid s) : Valid (cut s p i keep) := by
  constructor
  · simp [cut]
    exact fun _ gone zero => ⟨gone,zero⟩
  · simp only [cut]
    split
    · exact List.Pairwise.erase p ok.ordered
    · exact ok.ordered
  · intro q h
    simp only [cut] at h
    split at h
    · exact ok.width q (List.mem_of_mem_erase h)
    · exact ok.width q h
  · intro q nz
    by_cases same : q = p
    · subst q
      by_cases gone : (s.indexes p).erase i = []
      · simp [cut,DirectoryChain.write,gone,(distinct ok).not_mem_erase]
      · have occupied : p ∈ s.pages := (ok.present p nz).mpr (by
          intro h; simp [h] at gone)
        simp [cut,DirectoryChain.write,gone,occupied]
    · simp only [cut,DirectoryChain.write,if_neg same]
      split <;> simp [List.mem_erase_of_ne same,ok.present q nz]
  · intro q
    by_cases same : q = p
    · subst q
      simp only [cut,DirectoryChain.write,if_true]
      exact ⟨(ok.capacity p).1.erase i,Nat.le_trans List.length_erase_le (ok.capacity p).2⟩
    · simpa [cut,DirectoryChain.write,same] using ok.capacity q

theorem valid (ok : Valid s) : Valid (remove s p i keep).1 := by
  unfold remove
  split
  · exact cut_valid ok
  · exact ok

theorem success : (remove s p i keep).2 = true ↔ i ∈ s.indexes p := by
  by_cases yes : i ∈ s.indexes p <;> simp [remove,yes]

theorem failed (miss : i ∉ s.indexes p) : remove s p i keep = (s,false) := by
  simp [remove,miss]

theorem contents (s : State) (p i q : Nat) (keep : Bool) :
    (remove s p i keep).1.indexes q =
      if q = p then (s.indexes q).erase i else s.indexes q := by
  by_cases hit : i ∈ s.indexes p <;> by_cases eq : q = p <;>
    simp [remove,hit,cut,DirectoryChain.write,eq,List.erase_of_not_mem]

theorem membership (ok : Valid s) :
    j ∈ (remove s p i keep).1.indexes q ↔ j ∈ s.indexes q ∧ (q ≠ p ∨ j ≠ i) := by
  rw [contents]
  by_cases eq : q = p
  · by_cases same : j = i
    · simp [eq,same,(ok.capacity p).1.not_mem_erase]
    · simp [eq,same,List.mem_erase_of_ne same]
  · simp [eq]

theorem separate (ok : Valid s) (old : Separate s) : Separate (remove s p i keep).1 :=
  fun j q r a b => old j q r ((membership ok).mp a).1 ((membership ok).mp b).1

theorem retrieved (ok : Valid s) (old : Separate s) (hit : i ∈ s.indexes p) :
    j ∈ DirectoryLinks.entries (remove s p i keep).1 ↔ j ∈ DirectoryLinks.entries s ∧ j ≠ i := by
  rw [DirectoryLinks.complete (valid ok),DirectoryLinks.complete ok]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨before,other⟩ := (membership ok).mp h
    refine ⟨⟨q,before⟩,?_⟩
    rintro rfl
    exact other.elim (fun ne => ne (old _ _ _ before hit)) (fun ne => ne rfl)
  · rintro ⟨⟨q,h⟩,ne⟩
    exact ⟨q,(membership ok).mpr ⟨h,.inr ne⟩⟩

theorem alive_iff (hit : i ∈ s.indexes p) :
    (remove s p i keep).1.alive = false ↔ keep = false ∧
      (remove s p i keep).1.pages = [] ∧ (remove s p i keep).1.indexes 0 = [] := by
  simp [remove,cut,hit,and_assoc]

theorem tail_stays (ok : Valid s) (hit : i ∈ s.indexes p) (room : 1 < (s.indexes p).length) :
    (remove s p i keep).1.pages = s.pages ∧ (remove s p i keep).1.alive = true := by
  have nonempty : (s.indexes p).erase i ≠ [] := by
    have len := List.length_erase_of_mem hit
    intro bad
    rw [bad,List.length_nil] at len
    omega
  have pages : (remove s p i keep).1.pages = s.pages := by simp [remove,cut,hit,nonempty]
  refine ⟨pages,?_⟩
  by_cases zero : p = 0
  · subst p
    simp [remove,hit,cut,DirectoryChain.write,nonempty]
  · have member := (allocated ok hit).2.resolve_left zero
    have held : s.pages ≠ [] := fun h => by rw [h] at member; contradiction
    simp [remove,hit,cut,nonempty,held]

theorem unlink (ok : Valid s) (last : s.indexes p = [i]) {xs ys : List Nat}
    (atPage : s.pages = xs ++ p :: ys) :
    let result := (remove s p i keep).1
    result.pages = xs ++ ys ∧ DirectoryChain.read result p = none ∧
    linked result (previous s p) (next s p) := by
  obtain ⟨pos,front,_,fwd,rev⟩ := DirectoryLinks.around ok atPage
  let result := (remove s p i keep).1
  have pages : result.pages = xs ++ ys := by
    simp [result,remove,last,cut,atPage,List.erase_append_right _ front]
  have validResult : Valid result := valid ok
  have empty : result.indexes p = [] := by simp [result,contents,last]
  have gone : p ∉ result.pages :=
    fun h => ((validResult.present _ (Nat.ne_of_gt pos)).mp h) empty
  change result.pages = xs ++ ys ∧ DirectoryChain.read result p = none ∧ _
  refine ⟨pages,?_,?_⟩
  · simp [DirectoryChain.read,gone,Nat.ne_of_gt pos]
  · rw [rev,fwd]
    exact DirectoryLinks.across validResult pages

theorem root (ok : Valid s) (last : s.indexes 0 = [i]) :
    (remove s 0 i keep).1.pages = s.pages ∧ (remove s 0 i keep).1.indexes 0 = [] ∧
    ((remove s 0 i keep).1.alive = false ↔ keep = false ∧ s.pages = []) := by
  simp [remove,last,cut,DirectoryChain.write,List.erase_of_not_mem (positive ok)]

theorem last_child (last : s.indexes p = [i]) (only : s.pages = [p]) (nz : p ≠ 0) :
    (remove s p i keep).1.alive = false ↔ keep = false ∧ s.indexes 0 = [] := by
  simp [remove,last,only,cut,DirectoryChain.write,Ne.symm nz]

theorem retained (hit : i ∈ s.indexes p) : (remove s p i true).1.alive = true := by
  simp [remove,hit,cut]

theorem delete_result :
    (emptyDirDelete s).2 = true ↔ s.alive = true ∧ s.indexes 0 = [] ∧ s.pages.length ≠ 1 := by
  cases present : s.alive <;> by_cases zero : s.indexes 0 = [] <;>
    simp [emptyDirDelete,present,zero]
  cases s.pages with
  | nil => simp
  | cons a xs => cases xs <;> simp

theorem erased_root :
    s.alive = true → ((emptyDirDelete s).1.alive = false ↔ s.indexes 0 = [] ∧ s.pages = []) := by
  intro present
  by_cases zero : s.indexes 0 = [] <;> simp [emptyDirDelete,present,zero]
  cases s.pages with
  | nil => simp [empty]
  | cons a xs => cases xs <;> simp [present]

theorem delete_valid (ok : Valid s) : Valid (emptyDirDelete s).1 := by
  unfold emptyDirDelete
  split
  · exact ok
  · split
    · exact initial
    · exact ok
    · exact ok

theorem delete_no_loss (ok : Valid s) : (emptyDirDelete s).1.indexes p = s.indexes p := by
  unfold emptyDirDelete
  split
  · rfl
  next ready =>
    split
    · next none =>
      have root : s.indexes 0 = [] := by simp at ready; exact ready.2
      by_cases same : p = 0
      · rw [same,root];rfl
      have missing := ok.present p same
      rw [none] at missing
      simp at missing
      exact missing.symm
    · rfl
    · rfl


end XRPL.DirectoryShrink
