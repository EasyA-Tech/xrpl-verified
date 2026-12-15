import DirectoryChain

/-! Bidirectional link realization and retrieval at every cut of the chain. -/
namespace XRPL.DirectoryLinks
open DirectoryChain
variable {s : State} {p i : Nat} {xs ys : List Nat}

def linked (s : State) (a b : Nat) : Prop := next s a = b ∧ previous s b = a

theorem locate (fresh : p ∉ xs) : after p (xs ++ p::ys) = front ys := by
  induction xs with
  | nil => simp [after]
  | cons a xs ih =>
    have diff : p ≠ a := fun h => fresh (List.mem_cons.mpr (.inl h))
    simp [after,diff,ih (fun h => fresh (List.mem_cons_of_mem _ h))]

theorem around (ok : Valid s) (e : s.pages = xs ++ p::ys) :
    0 < p ∧ p ∉ xs ∧ p ∉ ys ∧ next s p = front ys ∧ previous s p = back xs := by
  have order := ok.ordered
  rw [e,List.pairwise_append] at order
  have pos := (ok.width p (by rw [e];simp)).1
  have before : p ∉ xs := fun h => (Nat.lt_irrefl _) (order.2.2 p h p (by simp))
  have later : p ∉ ys :=
    fun h => (Nat.lt_irrefl _) ((List.pairwise_cons.mp order.2.1).1 p h)
  refine ⟨pos,before,later,?_,?_⟩
  · simp only [next,Nat.ne_of_gt pos,if_false,e,locate before]
  · have absent : p ∉ ys.reverse := by simpa
    simp only [previous,Nat.ne_of_gt pos,if_false,e,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,locate absent,front,List.head?_reverse,back]

theorem read_link (ok : Valid s) (e : s.pages = xs ++ p::ys) :
    read s p = some ⟨back xs,front ys,s.indexes p⟩ := by
  obtain ⟨_,_,_,fwd,rev⟩ := around ok e
  have found : p ∈ s.pages := by rw [e];simp
  simp [DirectoryChain.read,alive ok found,found,fwd,rev]

theorem across (ok : Valid s) (e : s.pages = xs ++ ys) :
    linked s (back xs) (front ys) := by
  constructor
  · cases last : xs.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp last
      simp [back,next,e]
    | some n =>
      obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp last
      rw [List.append_assoc,List.singleton_append] at e
      simpa [back,last] using (around ok e).2.2.2.1
  · cases ys with
    | nil => simp [front,previous,e]
    | cons n post => exact (around ok e).2.2.2.2

theorem reciprocal (ok : Valid s) (present : p = 0 ∨ p ∈ s.pages) :
    linked s p (next s p) ∧ linked s (previous s p) p := by
  rcases present with rfl|mem
  · have one := across (xs := []) (ys := s.pages) ok rfl
    have two := across (xs := s.pages) (ys := []) ok (by simp)
    exact ⟨one,two⟩
  · obtain ⟨pre,post,e⟩ := List.mem_iff_append.mp mem
    obtain ⟨_,_,_,fwd,rev⟩ := around ok e
    have right := across (xs := pre ++ [p]) (ys := post) ok (by simpa using e)
    have left := across ok e
    rw [fwd,rev]
    refine ⟨?_,left⟩
    simpa [back] using right

def walk (s : State) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,p => if p = 0 then [] else p :: walk s n (next s p)

theorem tail_walk (ok : Valid s) (e : s.pages = xs ++ ys) :
    walk s ys.length (front ys) = ys := by
  induction ys generalizing xs with
  | nil => rfl
  | cons p post ih =>
    obtain ⟨pos,_,_,fwd,_⟩ := around ok e
    have rest := ih (xs := xs ++ [p]) (by simpa using e)
    change walk s (post.length+1) p = _
    rw [walk,if_neg (Nat.ne_of_gt pos),fwd,rest]

def entries (s : State) :=
  if s.alive then (0 :: walk s s.pages.length (next s 0)).flatMap s.indexes else []

theorem complete (ok : Valid s) : i ∈ entries s ↔ ∃ p, i ∈ s.indexes p := by
  have forward := tail_walk (xs := []) (ys := s.pages) ok rfl
  have exact : next s 0 = front s.pages := rfl
  rw [entries,exact,forward]
  constructor
  · split
    · intro hit
      obtain ⟨p,_,h⟩ := List.mem_flatMap.mp hit
      exact ⟨p,h⟩
    · simp
  · rintro ⟨p,h⟩
    obtain ⟨yes,mem⟩ := allocated ok h
    rw [if_pos yes]
    exact List.mem_flatMap.mpr ⟨p,List.mem_cons.mpr mem,h⟩


end XRPL.DirectoryLinks
