import BookTipBest

/-! Equivalence of consecutive successor queries to scanning the open
    interval. All failed attempts and the cursor after exhaustion are kept. -/
namespace XRPL.BookTipWalk
open BookTip
open BookTipBest (scan_hit scan_skip)

def succ (s : Cursor) (v : View) := (candidates s v).head?

def run (v : View) (s : Cursor) (ks : List Nat) :=
  ks.foldl (fun t k => advance t k (v.first k)) s

def Skipped (v : View) (ks : List Nat) := ∀ k ∈ ks, ¬ BookTip.Nonempty v k

variable {s : Cursor} {v : View} {r : Option Nat} {ks : List Nat} {k d i : Nat}

theorem sorted (sv : Sorted v) (s : Cursor) : (candidates s v).Pairwise (· < ·) :=
  List.Pairwise.filter _ sv

theorem least (sv : Sorted v) (first : succ s v = some k) :
    k ∈ v.keys ∧ s.book < k ∧ k < s.limit ∧
    ∀ j ∈ v.keys, s.book < j → j < s.limit → k ≤ j := by
  cases eq : candidates s v with
  | nil => simp [succ,eq] at first
  | cons x xs =>
    have h : x = k := Option.some.inj (by simpa [succ,eq] using first)
    subst x
    have ord := sorted sv s
    rw [eq,List.pairwise_cons] at ord
    obtain ⟨mem,a,b⟩ := eligible_iff.mp (show k ∈ candidates s v by simp [eq])
    refine ⟨mem,a,b,?_⟩
    intro j h lo hi
    have hit := (eligible_iff (s := s) (v := v)).mpr ⟨h,lo,hi⟩
    rw [eq,List.mem_cons] at hit
    rcases hit with rfl | found
    · exact Nat.le_refl _
    exact Nat.le_of_lt (ord.1 _ found)

theorem advance_candidates (sv : Sorted v) (eq : candidates s v = k::ks) :
    candidates (advance s k (v.first k)) v = ks := by
  have ord := sorted sv s
  rw [eq,List.pairwise_cons] at ord
  have lower := (eligible_iff.mp (show k ∈ candidates s v by simp [eq])).2.1
  have tail : (candidates s v).filter (fun j => decide (k < j)) = ks := by
    rw [eq,List.filter_cons,if_neg (by simp)]
    exact List.filter_eq_self.mpr fun j hj => decide_eq_true (ord.1 j hj)
  rw [← tail,candidates,candidates,List.filter_filter]
  apply List.filter_congr
  intro j _
  simp only [eligible,advance,decide_eq_true_eq]
  by_cases h : k < j
  · simp [h,Nat.lt_trans lower h]
  simp [h]

theorem relation (sv : Sorted v) (eq : candidates s v = k::ks)
    (failed : ¬ BookTip.Nonempty v k) (request : Option Nat) :
    scan v request s (candidates s v) =
      let u := advance s k (v.first k)
      let out := scan v request u (candidates u v)
      {out with tried := k::out.tried} := by
  simp only [eq,advance_candidates sv eq,scan_skip failed]

theorem scan_finish (skip : Skipped v ks) :
    scan v r s ks = ⟨false,run v s ks,ks,r⟩ := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨no,next⟩ := List.forall_mem_cons.mp skip
    rw [scan_skip no,ih next]
    rfl

theorem run_limit (v : View) (s : Cursor) (ks : List Nat) : (run v s ks).limit = s.limit := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (advance s k (v.first k))

theorem run_final (v : View) (s : Cursor) (ks : List Nat) :
    (run v s ks).book = ks.getLast?.getD s.book ∧
    (run v s ks).valid = s.valid ∧ (run v s ks).dir = s.dir ∧
    (run v s ks).entry = s.entry ∧ (run v s ks).quality = s.quality ∧
    (run v s ks).index = if ∃ j ∈ ks, v.first j = .empty then 0 else s.index := by
  induction ks generalizing s with
  | nil => simp [run]
  | cons k ks ih =>
    have eq : run v s (k::ks) = run v (advance s k (v.first k)) ks := rfl
    rw [eq]
    obtain ⟨book,a,b,c,d,index⟩ := ih (advance s k (v.first k))
    refine ⟨?_,a,b,c,d,?_⟩
    · rw [book]
      simp only [List.getLast?_cons,Option.getD_some,advance]
    · rw [index]
      by_cases h : v.first k = .empty
      · simp [advance,h]
      simp [advance,h]

theorem finish (h : (step s v).found = false) :
    step s v = ⟨false,run v (clear s) (candidates s v),candidates s v,erase s⟩ := by
  apply scan_finish
  intro k mem hit
  have := BookTipBest.found_iff.mpr ⟨k,mem,hit⟩
  exact Bool.false_ne_true (h.symm.trans this)

theorem trace (h : (scan v r s ks).found = true) :
    ∃ xs k ys d i, ks = xs ++ k::ys ∧ Skipped v xs ∧ v.first k = .hit d i ∧
    scan v r s ks = ⟨true,pick s v k d i,xs ++ [k],r⟩ := by
  induction ks generalizing s with
  | nil => contradiction
  | cons k ks ih =>
    by_cases good : BookTip.Nonempty v k
    · obtain ⟨d,i,hit⟩ := good
      exact ⟨[],k,ks,d,i,rfl,by simp [Skipped],hit,scan_hit hit⟩
    rw [scan_skip good] at h ⊢
    obtain ⟨xs,j,ys,d,i,eq,gone,hit,out⟩ := ih h
    refine ⟨k::xs,j,ys,d,i,by rw [eq];rfl,List.forall_mem_cons.mpr ⟨good,gone⟩,hit,?_⟩
    rw [out]
    rfl

theorem success (h : (step s v).found = true) :
    ∃ xs k ys d i, candidates s v = xs ++ k::ys ∧ Skipped v xs ∧ v.first k = .hit d i ∧
    step s v = ⟨true,pick s v k d i,xs ++ [k],erase s⟩ := by
  obtain ⟨xs,k,ys,d,i,eq,gone,hit,out⟩ := trace h
  rw [BookTipBest.pick_clear] at out
  exact ⟨xs,k,ys,d,i,eq,gone,hit,out⟩

theorem attempts (s : Cursor) (v : View) : (step s v).tried <+: candidates s v := by
  cases h : (step s v).found
  · rw [finish h]
    exact List.prefix_refl _
  · obtain ⟨xs,k,ys,d,i,eq,_,_,out⟩ := success h
    rw [out,eq]
    exact ⟨ys,by simp⟩

theorem bound (s : Cursor) (v : View) : (step s v).tried.length ≤ v.keys.length :=
  Nat.le_trans (attempts s v).length_le List.filter_sublist.length_le

end XRPL.BookTipWalk
