import DirectoryGrow
import DirectoryShrink

/-! Exact local changes to page links on insertion and removal. -/
namespace XRPL.DirectoryFrame
open DirectoryChain
variable {s t : State} {p q i : Nat} {fixed keep : Bool} {d : Dir}
  {xs ys : List Nat}

def follow (pages : List Nat) (q : Nat) :=
  if q = 0 then front pages else after q pages

theorem reversed (s : State) (q : Nat) : previous s q = follow s.pages.reverse q := by
  simp [previous,follow,front,back]

theorem skip (nz : p ≠ 0) (missing : p ∉ ys) : after q ys ≠ p := by
  induction ys with
  | nil => exact Ne.symm nz
  | cons a rest ih =>
    have tail : p ∉ rest := fun h => missing (List.mem_cons_of_mem _ h)
    rw [after]
    split
    · cases rest with
      | nil => exact Ne.symm nz
      | cons b rest => exact fun h => tail (List.mem_cons.mpr (.inl (Eq.symm h)))
    · exact ih tail

theorem start (fresh : p ∉ xs) :
    front (xs ++ ys) = if front (xs ++ p::ys) = p then front ys else front (xs ++ p::ys) := by
  cases xs <;> simp [front]
  next a xs =>
    have diff : a ≠ p := fun h => fresh (List.mem_cons.mpr (.inl (Eq.symm h)))
    simp [diff]

theorem later (nz : p ≠ 0) (diff : q ≠ p) (pre : p ∉ xs) (post : p ∉ ys) :
    after q (xs ++ ys) = if after q (xs ++ p::ys) = p then front ys else after q (xs ++ p::ys) := by
  induction xs with
  | nil => simp [after,diff,skip nz post]
  | cons a rest ih =>
    have fresh : p ∉ rest := fun h => pre (List.mem_cons_of_mem _ h)
    by_cases head : q = a
    · simpa [after,head] using start (ys := ys) fresh
    · simp [after,head,ih fresh]

theorem bypass (nz : p ≠ 0) (diff : q ≠ p) (pre : p ∉ xs) (post : p ∉ ys) :
    follow (xs ++ ys) q =
      if follow (xs ++ p::ys) q = p then front ys else follow (xs ++ p::ys) q := by
  by_cases zero : q = 0
  · simpa [follow,zero] using start (ys := ys) pre
  · simpa [follow,zero] using later nz diff pre post

theorem splice (ok : Valid s) (old : s.pages = xs ++ p::ys)
    (new : t.pages = xs ++ ys) (diff : q ≠ p) :
    next t q = (if next s q = p then next s p else next s q) ∧
    previous t q = (if previous s q = p then previous s p else previous s q) := by
  obtain ⟨pos,pre,post,fwd,rev⟩ := DirectoryLinks.around ok old
  have nz := Nat.ne_of_gt pos
  constructor
  · rw [fwd]
    change follow t.pages q = if follow s.pages q = p then _ else follow s.pages q
    rw [new,old,bypass nz diff pre post]
  · rw [rev,reversed,reversed,new,old,List.reverse_append,List.reverse_append,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    have pre' : p ∉ xs.reverse := by simpa
    have post' : p ∉ ys.reverse := by simpa
    simpa [front,back] using bypass nz diff post' pre'

theorem unlink (ok : Valid s) (last : s.indexes p = [i]) (nz : p ≠ 0) (diff : q ≠ p) :
    let result := (remove s p i keep).1
    next result q = (if next s q = p then next s p else next s q) ∧
    previous result q = (if previous s q = p then previous s p else previous s q) ∧
    result.indexes q = s.indexes q := by
  have mem := (ok.present p nz).mpr (by simp [last])
  obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp mem
  have change := (DirectoryShrink.unlink (keep := keep) ok last e).1
  have links := splice ok e change diff
  exact ⟨links.1,links.2,by simp [DirectoryShrink.contents,diff]⟩

theorem append (ok : Valid s) (h : add fixed d s i = .ok p t)
    (full : (s.indexes (back s.pages)).length = 32) (seen : q = 0 ∨ q ∈ s.pages) :
    next t q = (if q = back s.pages then p else next s q) ∧
    previous t q = (if q = 0 then p else previous s q) ∧ t.indexes q = s.indexes q := by
  obtain ⟨id,new,⟨tailNext,pagePrev⟩,⟨pageNext,rootPrev⟩,_⟩ :=
    DirectoryGrow.new_page ok h full
  have diff : q ≠ p := by
    rcases seen with rfl|mem
    · omega
    · have := (DirectoryGrow.maximum ok).2.2 q mem
      omega
  have now : q = 0 ∨ q ∈ t.pages :=
    seen.imp_right (fun mem => by rw [new];exact List.mem_append_left _ mem)
  have valid := DirectoryGrow.added ok h
  obtain ⟨forward,reverse⟩ :=
    splice (t := s) (xs := s.pages) (ys := []) valid new (by simp) diff
  obtain ⟨⟨_,left⟩,⟨right,_⟩⟩ := DirectoryLinks.reciprocal valid now
  refine ⟨?_,?_,by rw [DirectoryGrow.contents h,if_neg diff]⟩
  · split
    · next last => rw [last,tailNext]
    next before =>
      have no : next t q ≠ p := by
        intro same
        rw [same,pagePrev] at left
        exact before left.symm
      rw [forward,if_neg no]
  · split
    · next root => rw [root,rootPrev]
    next child =>
      have no : previous t q ≠ p := by
        intro same
        rw [same,pageNext] at right
        exact child right.symm
      rw [reverse,if_neg no]

theorem other (ok : Valid s) (h : add fixed d s i = .ok p t)
    (room : (s.indexes (back s.pages)).length < 32) (diff : q ≠ p) :
    DirectoryChain.read t q = DirectoryChain.read s q := by
  obtain ⟨page,same,on⟩ := DirectoryGrow.existing_page ok h room
  have indexes : t.indexes q = s.indexes q := by rw [DirectoryGrow.contents h,if_neg diff]
  cases alive : s.alive with
  | true => simp [DirectoryChain.read,same,on,alive,next,previous,indexes]
  | false =>
    have initial := (ok.absent alive).1
    have zero : q ≠ 0 := by simpa [page,initial,back] using diff
    simp [DirectoryChain.read,same,initial,zero]

theorem remove_retained (ok : Valid s) (hit : i ∈ s.indexes p)
    (room : 1 < (s.indexes p).length) (diff : q ≠ p) :
    DirectoryChain.read (remove s p i keep).1 q = DirectoryChain.read s q := by
  obtain ⟨same,on⟩ := DirectoryShrink.tail_stays (keep := keep) ok hit room
  simp [DirectoryChain.read,same,on,(allocated ok hit).1,next,previous,
    DirectoryShrink.contents,diff]

theorem removed_root (ok : Valid s) (last : s.indexes 0 = [i]) (child : q ≠ 0) :
    DirectoryChain.read (remove s 0 i keep).1 q = DirectoryChain.read s q := by
  obtain ⟨same,_,_⟩ := DirectoryShrink.root (keep := keep) ok last
  by_cases mem : q ∈ s.pages
  · have on := DirectoryChain.alive (DirectoryShrink.valid (p := 0) (i := i) (keep := keep) ok)
      (p := q) (same.symm ▸ mem)
    simp [DirectoryChain.read,on,DirectoryChain.alive ok mem,same,next,previous,
      DirectoryShrink.contents,child]
  · simp [DirectoryChain.read,child,same,mem]

theorem release_difference (ok : Valid s) :
    choose true s ≠ choose false s ↔
      s.alive = true ∧ (s.indexes (back s.pages)).length = 32 ∧
      262144 ≤ back s.pages+1 ∧ back s.pages+1 < 2^64 := by
  have size := (ok.capacity (back s.pages)).2
  unfold choose
  dsimp only [limit,if_true,Bool.false_eq_true,if_false]
  cases active : s.alive <;> simp
  by_cases openPage : (s.indexes (back s.pages)).length < 32 <;>
    by_cases old : back s.pages+1 < 262144 <;>
    by_cases word : back s.pages+1 < 2^64 <;> simp [openPage,old,word] <;> omega

theorem activated (r : Activation.Rules) (ok : Valid s) :
    choose (Activation.enabled r AmendmentTable.fixDirectoryLimit.id) s ≠ choose false s ↔
      Activation.Active r AmendmentTable.fixDirectoryLimit.id ∧ s.alive = true ∧
      (s.indexes (back s.pages)).length = 32 ∧
      262144 ≤ back s.pages+1 ∧ back s.pages+1 < 2^64 := by
  rw [← Activation.enabled_iff]
  cases Activation.enabled r AmendmentTable.fixDirectoryLimit.id <;>
    simp [release_difference ok]

end XRPL.DirectoryFrame
