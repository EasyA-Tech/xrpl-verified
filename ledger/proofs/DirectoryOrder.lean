import DirectoryBook

/-! Sorted owner insertion and append order for book directories. -/
namespace XRPL.DirectoryOrder
open DirectoryChain
open DirectoryLinks (entries)
variable {s t : State} {d : Dir} {i p : Nat} {fixed keep : Bool} {xs : List Nat}

def lower (i : Nat) : List Nat → List Nat
  | [] => [i]
  | a::as => if i ≤ a then i::a::as else a::lower i as

theorem perm (i : Nat) (xs : List Nat) : (lower i xs).Perm (i::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons a as ih =>
    rw [lower]
    split
    · exact .refl _
    · exact (List.Perm.cons a ih).trans (List.Perm.swap i a as)

theorem sorted (i : Nat) (order : xs.Pairwise (· ≤ ·)) :
    (lower i xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [lower]
  | cons a as ih =>
    obtain ⟨minimal,rest⟩ := List.pairwise_cons.mp order
    rw [lower]
    split
    · next lo =>
      refine List.Pairwise.cons ?_ order
      intro j mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact lo
      · exact Nat.le_trans lo (minimal j h)
    · next lo =>
      refine List.Pairwise.cons ?_ (ih rest)
      intro j mem
      rcases List.mem_cons.mp ((perm _ _).mem_iff.mp mem) with rfl|h
      · omega
      · exact minimal j h

theorem lower_bound (a p : Nat) (xs ys : List Nat)
    (sortedCopy : ys.Pairwise (· ≤ ·)) (same : ys.Perm xs) (i : Nat) :
    lower i ys = OfferPages.put (.owner a p) xs i := by
  exact List.Perm.eq_of_sorted (fun _ _ _ _ => Nat.le_antisymm)
    (sorted i sortedCopy) (OfferPages.sorted a p xs i)
    (((perm i ys).trans (List.Perm.cons i same)).trans (OfferPages.placed _ _ _).symm)

theorem duplicate (h : choose fixed s = some p) :
    add fixed d s i = .duplicate ↔ i ∈ s.indexes p := by
  by_cases held : i ∈ s.indexes p <;> simp [add,h,held]

def pages (s : State) := 0 :: s.pages

theorem layout (ok : Valid s) : entries s = (pages s).flatMap s.indexes := by
  have chain : DirectoryLinks.walk s s.pages.length (next s 0) = s.pages :=
    DirectoryLinks.tail_walk (xs := []) (ys := s.pages) ok rfl
  cases h : s.alive with
  | true => simp only [entries,h,if_true,chain,pages]
  | false =>
    obtain ⟨nil,root⟩ := ok.absent h
    simp [entries,h,pages,nil,root]

theorem unchanged {f g : Nat → List Nat} (same : ∀ p ∈ xs, f p = g p) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    simp [head,ih tail]

theorem order (ok : Valid s) : (pages s).Nodup :=
  List.nodup_cons.mpr ⟨positive ok,distinct ok⟩

theorem appended {directory : Nat} (ok : Valid s)
    (h : add fixed (.book directory) s i = .ok p t) :
    entries t = entries s ++ [i] := by
  rw [layout (DirectoryGrow.added ok h),layout ok]
  have room := (ok.capacity (back s.pages)).2
  rcases Nat.lt_or_eq_of_le room with openPage|full
  · obtain ⟨id,same,_⟩ := DirectoryGrow.existing_page ok h openPage
    have endp : (pages s).getLast? = some p := by
      rw [id,pages]
      cases g : s.pages with
      | nil => rfl
      | cons a as =>
        simp [back]
        cases hlast : (a::as).getLast? with
        | none => simp at hlast
        | some q => rfl
    obtain ⟨earlier,old⟩ := List.getLast?_eq_some_iff.mp endp
    have preserve : pages t = pages s := by rw [pages,pages,same]
    have nd := order ok
    rw [old] at nd
    have other : earlier.flatMap t.indexes = earlier.flatMap s.indexes := by
      apply unchanged
      intro q hit
      have diff : q ≠ p := (List.pairwise_append.mp nd).2.2 q hit p (by simp)
      rw [DirectoryGrow.contents h,if_neg diff]
    rw [preserve,old,List.flatMap_append,List.flatMap_append,other]
    simp [DirectoryGrow.contents h,Dir.ref,OfferPages.put]
  · obtain ⟨id,new,_,_,singleton⟩ := DirectoryGrow.new_page ok h full
    have sides : pages t = pages s ++ [p] := by simp [pages,new]
    have other : (pages s).flatMap t.indexes = (pages s).flatMap s.indexes := by
      apply unchanged
      intro q hit
      have diff : q ≠ p := by
        rcases List.mem_cons.mp hit with rfl|m
        · omega
        · have := (DirectoryGrow.maximum ok).2.2 _ m
          omega
      rw [DirectoryGrow.contents h,if_neg diff]
    rw [sides,List.flatMap_append,other]
    simp [singleton]

theorem page_drops {f : Nat → List Nat} (zero : f p = []) (xs : List Nat) :
    (xs.erase p).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hit : a = p
    · simp [hit,zero]
    · rw [List.erase_cons_tail (by simp [hit,Ne.symm hit])]
      simp [ih]

theorem erase_order (ok : Valid s) (separate : Separate s) (hit : i ∈ s.indexes p) :
    entries (remove s p i keep).1 = (entries s).erase i := by
  let z := (remove s p i keep).1
  rw [layout (DirectoryShrink.valid ok),layout ok]
  have retained : (pages z).flatMap z.indexes = (pages s).flatMap z.indexes := by
    by_cases gone : (s.indexes p).erase i = []
    · have zero : z.indexes p = [] := by simp [z,DirectoryShrink.contents,gone]
      have same : z.pages = s.pages.erase p := by simp [z,remove,hit,cut,gone]
      simp only [pages,same,List.flatMap_cons,page_drops zero]
    · have same : z.pages = s.pages := by simp [z,remove,hit,cut,gone]
      rw [pages,pages,same]
  rw [retained]
  have alloc := List.mem_cons.mpr (allocated ok hit).2
  obtain ⟨left,right,split⟩ := List.mem_iff_append.mp alloc
  change pages s = left ++ p :: right at split
  have nodup := order ok
  rw [split,List.Nodup,List.pairwise_append] at nodup
  have bef : ∀ q ∈ left, q ≠ p := fun q a => nodup.2.2 q a p (by simp)
  have aft : ∀ q ∈ right, q ≠ p := fun q a => Ne.symm ((List.pairwise_cons.mp nodup.2.1).1 q a)
  have before := unchanged (xs := left) (f := z.indexes) (g := s.indexes)
    (fun q h => by simp only [z,DirectoryShrink.contents,if_neg (bef _ h)])
  have after := unchanged (xs := right) (f := z.indexes) (g := s.indexes)
    (fun q h => by simp only [z,DirectoryShrink.contents,if_neg (aft _ h)])
  have absent : i ∉ left.flatMap s.indexes := by
    intro mem
    obtain ⟨q,hq,whereq⟩ := List.mem_flatMap.mp mem
    exact bef q hq (separate i q p whereq hit)
  rw [split,List.flatMap_append,List.flatMap_append,List.flatMap_cons,List.flatMap_cons,
    List.erase_append_right _ absent,List.erase_append_left _ hit,before,after]
  simp only [z,DirectoryShrink.contents,if_true]

theorem unique (ok : Valid s) (separate : Separate s) : (entries s).Nodup := by
  rw [layout ok,List.Nodup,List.pairwise_flatMap]
  refine ⟨fun p _ => (ok.capacity p).1,?_⟩
  apply List.Pairwise.imp _ (order ok)
  intro a b ne x hx y hy eq
  subst y
  exact ne (separate x a b hx hy)

theorem restored {directory : Nat} (ok : Valid s) (separate : Separate s)
    (new : ∀ q, i ∉ s.indexes q) (h : add fixed (.book directory) s i = .ok p t) :
    entries (remove t p i keep).1 = entries s := by
  have seen : i ∈ t.indexes p := (DirectoryGrow.found h).mpr (.inr ⟨rfl,rfl⟩)
  have prior : i ∉ entries s := fun hit => by
    obtain ⟨q,hq⟩ := (DirectoryLinks.complete ok).mp hit
    exact new _ hq
  rw [erase_order (DirectoryGrow.added ok h) (DirectoryGrow.separate separate new h) seen,
    appended ok h,List.erase_append_right _ prior]
  simp


end XRPL.DirectoryOrder
