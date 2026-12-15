import BookTipQueue

/-! Several directories in one visible quality interval. Each step
    exposes a post-removal chain view with all live successors, discarding
    only earlier keys below the next cursor. No external edits enter. -/
namespace XRPL.BookTipBatch
open DirectoryChain (State Valid Separate read)
open DirectoryLinks (entries)
open BookTip (View Cursor Head candidates pick step erase)
open BookTipQueue (drop)
open BookTipHistory (hits calls)

abbrev Chains := Nat → State
def Sound (b : Chains) := ∀ k, Valid (b k) ∧ Separate (b k)
def Inside (c : Cursor) (ks : List Nat) :=
  ks.Pairwise (· < ·) ∧ ∀ k ∈ ks, c.book < k ∧ k < c.limit

def view (b : Chains) (ks : List Nat) : View :=
  ⟨ks.filter (fun k => (b k).alive),
    fun k => BookTipPage.first k (read (b k)) (b k).pages.length,fun _ => true⟩

def agenda (b : Chains) (ks : List Nat) :=
  ks.flatMap (fun k => (entries (b k)).map (fun i => (k,i)))

def update (b : Chains) (k i : Nat) : Chains :=
  fun j => if j = k then drop (b k) i else b j

def later (k : Nat) (ks : List Nat) := ks.filter (fun j => decide (k ≤ j))

def views : Nat → Chains → List Nat → List View
  | 0,_,_ => []
  | n+1,b,ks =>
    view b ks :: match agenda b ks with
    | [] => []
    | (k,i)::_ => views n (update b k i) (later k ks)

def pair (c : Cursor) := (c.book + 1,c.index)

variable {b : Chains} {c : Cursor} {k i n : Nat} {ks : List Nat}
  {xs : List Nat} {ys : List (Nat × Nat)}

theorem available (ok : Sound b) (ks : List Nat) (k : Nat) :
    BookTip.Nonempty (view b ks) k ↔ entries (b k) ≠ [] :=
  BookTipPage.exists_hit (ok k).1
    (fun _ _ => rfl) (Nat.le_refl _) k

theorem unchanged (ne : k ∉ ks) (i : Nat) : agenda (update b k i) ks = agenda b ks := by
  induction ks with
  | nil => rfl
  | cons a as ih =>
    have diff : a ≠ k := fun h => ne (List.mem_cons.mpr (.inl h.symm))
    have tail : k ∉ as := fun h => ne (List.mem_cons_of_mem _ h)
    rw [agenda,List.flatMap_cons,agenda,List.flatMap_cons]
    rw [show update b k i a = b a from if_neg diff]
    exact congrArg _ (ih tail)

theorem consume (ok : Sound b) (sorted : ks.Pairwise (· < ·))
    (h : agenda b ks = (k,i)::ys) :
    k ∈ ks ∧ (∃ tail, entries (b k) = i::tail) ∧
    (∀ j ∈ ks, entries (b j) ≠ [] → k ≤ j) ∧
    agenda (update b k i) (later k ks) = ys := by
  induction ks with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp sorted
    change (entries (b a)).map (fun x => (a,x)) ++ agenda b as = _ at h
    cases ha : entries (b a) with
    | nil =>
      simp only [ha,List.map_nil,List.nil_append] at h
      obtain ⟨mem,seen,least,gone⟩ := ih tail h
      have lt := order _ mem
      refine ⟨List.mem_cons_of_mem _ mem,seen,?_,?_⟩
      · intro j hj has
        rcases List.mem_cons.mp hj with rfl | hmem
        · contradiction
        exact least j hmem has
      · rw [later,List.filter_cons,if_neg (by simp [Nat.not_le.mpr lt])]
        exact gone
    | cons x more =>
      simp only [ha,List.map_cons,List.cons_append,List.cons.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      refine ⟨List.mem_cons_self,⟨more,ha⟩,?_,?_⟩
      · intro j mem _
        rcases List.mem_cons.mp mem with rfl | here
        · exact Nat.le_refl _
        exact Nat.le_of_lt (order j here)
      · have ne : a ∉ as := fun h => Nat.lt_irrefl _ (order a h)
        have keep : later a (a::as) = a::as := List.filter_eq_self.mpr (by
          intro j mem
          rcases List.mem_cons.mp mem with rfl | found
          · simp
          exact decide_eq_true (Nat.le_of_lt (order _ found)))
        rw [keep]
        change (entries (update b a x a)).map _ ++ agenda (update b a x) as = _
        rw [unchanged ne,show update b a x a = drop (b a) x from if_pos rfl,
          (BookTipQueue.reduction (ok a).1 (ok a).2 ha).2.2]

theorem preserved (ok : Sound b) (h : entries (b k) = i::xs) : Sound (update b k i) := by
  intro j
  by_cases eq : j = k
  · subst j
    rw [update,if_pos rfl]
    have out := BookTipQueue.reduction (ok k).1 (ok k).2 h
    exact ⟨out.1,out.2.1⟩
  rw [update,if_neg eq]
  exact ok j

theorem found (ok : Sound b) (interval : Inside c ks) (h : agenda b ks = (k,i)::ys) :
    (step c (view b ks)).found = true ∧
    (step c (view b ks)).tip = pick c (view b ks) k
      (OfferIndex.page k (BookTipQueue.current (b k))) i := by
  obtain ⟨mem,⟨rest,seen⟩,least,_⟩ := consume ok interval.1 h
  obtain ⟨live,_,hit⟩ := BookTipQueue.front_entry (ok k).1 seen k
  have order : BookTip.Sorted (view b ks) := List.Pairwise.filter _ interval.1
  have here : k ∈ candidates c (view b ks) :=
    BookTip.eligible_iff.mpr ⟨List.mem_filter.mpr ⟨mem,live⟩,interval.2 k mem⟩
  have pass := BookTipBest.found_iff.mpr (show ∃ j ∈ candidates c (view b ks),
    BookTip.Nonempty (view b ks) j from ⟨k,here,⟨_,_,hit⟩⟩)
  obtain ⟨j,d,x,⟨⟨present,which,minimum⟩,chosen⟩⟩ := BookTipBest.best order pass
  have inKeys : j ∈ ks := (List.mem_filter.mp (BookTip.eligible_iff.mp present).1).1
  have lower := least j inKeys ((available ok ks j).mp ⟨d,x,which⟩)
  have upper := minimum k here ⟨_,_,hit⟩
  have eq : j = k := Nat.le_antisymm upper lower
  subst j
  change (view b ks).first k = _ at hit
  obtain ⟨rfl,rfl⟩ := Head.hit.inj (which.symm.trans hit)
  exact ⟨pass,chosen⟩

theorem done (ok : Sound b) (none : agenda b ks = []) (c : Cursor) :
    (step c (view b ks)).found = false := by
  apply BookTipBest.unavailable.mpr
  intro j mem _ _ has
  have seen := (available ok ks j).mp has
  cases h : entries (b j) with
  | nil => contradiction
  | cons x xs =>
    have yes : (j,x) ∈ agenda b ks := List.mem_flatMap.mpr
      ⟨j,(List.mem_filter.mp mem).1,List.mem_map.mpr ⟨x,by rw [h];simp,rfl⟩⟩
    simp [none] at yes

theorem bounded (interval : Inside c ks) (mem : k ∈ ks) (v : View) (d i : Nat) :
    Inside (pick c v k d i) (later k ks) := by
  refine ⟨List.Pairwise.filter _ interval.1,?_⟩
  intro j hj
  obtain ⟨present,higher⟩ := List.mem_filter.mp hj
  have lower := of_decide_eq_true higher
  have lo := (interval.2 k mem).1
  exact ⟨by change k-1 < j; omega,(interval.2 j present).2⟩

theorem fifo (ok : Sound b) (inside : Inside c ks) (budget : (agenda b ks).length < n) :
    (hits c (views n b ks)).map pair = agenda b ks ∧
    calls c (views n b ks) = (erase c).toList ++ (agenda b ks).map Prod.snd ∧
    (views n b ks).length = (agenda b ks).length + 1 := by
  induction n generalizing b c ks with
  | zero => omega
  | succ n ih =>
    cases h : agenda b ks with
    | nil =>
      have miss := done ok h c
      simp [views,h,BookTipHistory.miss miss,BookTipHistory.finished miss]
    | cons x xs =>
      obtain ⟨k,i⟩ := x
      obtain ⟨mem,⟨tail,seen⟩,_,gone⟩ := consume ok inside.1 h
      obtain ⟨pass,chosen⟩ := found ok inside h
      let next := pick c (view b ks) k (OfferIndex.page k (BookTipQueue.current (b k))) i
      have nextInside : Inside next (later k ks) := bounded inside mem _ _ _
      have nextBudget : (agenda (update b k i) (later k ks)).length < n := by
        rw [h,List.length_cons] at budget
        rw [gone]
        omega
      obtain ⟨order,deleted,len⟩ := ih (preserved ok seen) nextInside nextBudget
      rw [gone] at order deleted len
      have key : erase next = some i := rfl
      have lower := (inside.2 k mem).1
      have name : pair next = (k,i) := by
        change (k-1+1,i) = (k,i)
        rw [Nat.sub_add_cancel (by omega)]
      change (step c (view b ks)).tip = next at chosen
      rw [views]
      simp only [h,BookTipHistory.hit pass,BookTipHistory.called pass,chosen,
        List.map_cons,order,deleted,len,name,key,List.length_cons,Option.toList_some,
        List.singleton_append,and_self]

theorem qualities {base : Nat} (ok : Sound b) (inside : Inside c ks)
    (budget : (agenda b ks).length < n) (one : BookTipRange.Single base c) :
    ((agenda b ks).map (fun z => z.1 % 2^64)).Pairwise (· ≤ ·) := by
  rw [← (fifo ok inside budget).1,List.map_map]
  have eq : (hits c (views n b ks)).map ((fun z : Nat × Nat => z.1 % 2^64) ∘ pair) =
      (hits c (views n b ks)).map Cursor.quality := by
    apply List.map_congr_left
    intro cursor mem
    obtain ⟨⟨⟨align,_,_⟩,_,word,_,width⟩,_⟩ :=
      BookTipRange.history one (views n b ks) cursor mem
    change (cursor.book+1) % 2^64 = cursor.quality
    omega
  rw [eq,List.pairwise_map]
  exact BookTipRange.nondecreasing one _

end XRPL.BookTipBatch
