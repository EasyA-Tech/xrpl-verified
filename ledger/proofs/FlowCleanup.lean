import StrandSelectPrior

/-! Ordered cleanup of the removed-offer flat set in StrandFlow.h 842–896. -/
namespace XRPL.FlowCleanup
open StrandSelectPrior (Offer prior)

def add (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if n < x then n :: x :: xs
    else if n = x then x :: xs else x :: add n xs

def keys (xs : List Nat) : List Nat := xs.foldr add []

variable {n k : Nat} {xs ys : List Nat}

theorem mem_add : n ∈ add k xs ↔ n = k ∨ n ∈ xs := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih =>
    rw [add]
    split
    · simp
    split
    next eq => simp [eq]
    simp [ih,or_left_comm]

theorem mem : n ∈ keys xs ↔ n ∈ xs := by
  induction xs with
  | nil => simp [keys]
  | cons x xs ih =>
    change n ∈ add x (keys xs) ↔ _
    rw [mem_add,ih,List.mem_cons]

structure Query where
  old : Nat → Nat → Option Offer
  erase : Nat → Nat → Nat

structure Result where
  view : Nat
  permanent : List Nat
  deriving DecidableEq, Repr

def allowed (f : Query) (checkFunds : Bool) (view key : Nat) : Bool :=
  !checkFunds || !prior true (f.old view key)

def visit (f : Query) (checkFunds : Bool) (view : Nat) : List Nat → Result
  | [] => ⟨view,[]⟩
  | key :: tail =>
    let ok := allowed f checkFunds view key
    let next := visit f checkFunds (f.erase view key) tail
    if ok then ⟨next.view,key :: next.permanent⟩ else next

def clean (f : Query) (checkFunds : Bool) (start : Result) (removed : List Nat) : Result :=
  let fresh := visit f checkFunds start.view (keys removed)
  ⟨fresh.view,keys (start.permanent ++ fresh.permanent)⟩

theorem ordered_add (k : Nat) (sort : xs.Pairwise (· < ·)) :
    (add k xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [add]
  | cons x xs ih =>
    obtain ⟨min,tail⟩ := List.pairwise_cons.mp sort
    rw [add]
    split
    next le =>
      refine List.pairwise_cons.mpr ⟨?_,sort⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | inside
      · exact le
      exact Nat.lt_trans le (min y inside)
    split
    · exact sort
    refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
    intro y hy
    rcases mem_add.mp hy with rfl | inside
    · omega
    exact min _ inside

theorem ordered (xs : List Nat) : (keys xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons k xs ih => exact ordered_add k ih

theorem nodup (xs : List Nat) : (keys xs).Nodup :=
  (ordered xs).imp (fun h => Nat.ne_of_lt h)

theorem normalized (sort : xs.Pairwise (· < ·)) : keys xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨least,tail⟩ := List.pairwise_cons.mp sort
    change add x (keys xs) = x :: xs
    rw [ih tail]
    cases xs with
    | nil => rfl
    | cons y ys => rw [add,if_pos (least y (List.mem_cons_self ..))]

theorem idempotent (xs : List Nat) : keys (keys xs) = keys xs := normalized (ordered xs)

variable {f : Query} {checkFunds : Bool} {start : Result} {removed : List Nat} {v : Nat}

def before (f : Query) (v : Nat) (removed : List Nat) (n : Nat) : Nat :=
  ((keys removed).filter (· < n)).foldl f.erase v

theorem visit_view :
    (visit f checkFunds v xs).view = xs.foldl f.erase v := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [visit,List.foldl_cons]
    split <;> exact ih

theorem visit_mem (sort : xs.Pairwise (· < ·)) :
    n ∈ (visit f checkFunds v xs).permanent ↔
    n ∈ xs ∧ allowed f checkFunds ((xs.filter (· < n)).foldl f.erase v) n = true := by
  induction xs generalizing v with
  | nil => simp [visit]
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sort
    have step : n ∈ (visit f checkFunds v (x :: xs)).permanent ↔
        (n = x ∧ allowed f checkFunds v x = true) ∨
        n ∈ (visit f checkFunds (f.erase v x) xs).permanent := by
      simp only [visit]
      split <;> simp_all
    rw [step,ih tail,List.mem_cons,List.filter_cons]
    by_cases eq : n = x
    · subst n
      have miss : x ∉ xs := fun h => Nat.lt_irrefl _ (lt _ h)
      have skip : xs.filter (· < x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        exact fun h => Nat.lt_asymm (lt y hy) (of_decide_eq_true h)
      simp [skip,miss]
    by_cases has : n ∈ xs
    · simp [eq,has,lt n has]
    simp [eq,has]

theorem clean_mem : n ∈ (clean f checkFunds start removed).permanent ↔
    n ∈ start.permanent ∨ (n ∈ removed ∧
      allowed f checkFunds (before f start.view removed n) n = true) := by
  simp only [clean,mem,List.mem_append,visit_mem (ordered removed),before]

theorem clean_view : (clean f checkFunds start removed).view =
    (keys removed).foldl f.erase start.view := visit_view

theorem clean_sorted : (clean f checkFunds start removed).permanent.Pairwise (· < ·) :=
  ordered _

theorem clean_nodup : (clean f checkFunds start removed).permanent.Nodup := nodup _

theorem monotone : start.permanent ⊆ (clean f checkFunds start removed).permanent :=
  fun _ h => clean_mem.mpr (.inl h)

theorem subset : (clean f checkFunds start removed).permanent ⊆ start.permanent ++ removed := by
  intro n h
  rw [clean_mem] at h
  exact List.mem_append.mpr (h.imp_right And.left)

theorem direct : n ∈ (clean f false start removed).permanent ↔
    n ∈ start.permanent ∨ n ∈ removed := by simp [clean_mem,allowed]

theorem empty (sort : start.permanent.Pairwise (· < ·)) : clean f checkFunds start [] = start := by
  simp only [clean,show keys [] = [] from rfl,visit,List.append_nil,normalized sort]

theorem sorted_ext (a : xs.Pairwise (· < ·)) (b : ys.Pairwise (· < ·))
    (eq : ∀ n, n ∈ xs ↔ n ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := eq y; simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := eq x; simp at this
    | cons y ys =>
      obtain ⟨hx,tx⟩ := List.pairwise_cons.mp a
      obtain ⟨hy,ty⟩ := List.pairwise_cons.mp b
      have heads : x = y := by
        have left := List.mem_cons.mp ((eq x).mp (List.mem_cons_self ..))
        have right := List.mem_cons.mp ((eq y).mpr (List.mem_cons_self ..))
        by_cases h : x = y
        · exact h
        have u := hx y (right.resolve_left (Ne.symm h))
        have v := hy x (left.resolve_left h)
        omega
      subst y
      apply congrArg (x :: ·)
      apply ih tx ty
      intro n
      by_cases h : x = n
      · subst n
        exact iff_of_false (fun a => Nat.lt_irrefl _ (hx _ a)) (fun b => Nat.lt_irrefl _ (hy _ b))
      simpa [Ne.symm h] using eq n

theorem keys_ext (eq : ∀ n, n ∈ xs ↔ n ∈ ys) : keys xs = keys ys :=
  sorted_ext (ordered _) (ordered _) (fun n => mem.trans ((eq n).trans mem.symm))

theorem invariant (eq : ∀ n, n ∈ xs ↔ n ∈ ys) :
    clean f checkFunds start xs = clean f checkFunds start ys := by
  unfold clean
  rw [keys_ext eq]

theorem deferred (new : n ∉ start.permanent) (seen : n ∈ removed) :
    n ∉ (clean f checkFunds start removed).permanent ↔
      checkFunds = true ∧ ∃ o,
        f.old (before f start.view removed n) n = some o ∧ o.expired = false ∧
        (o.before ≠ o.after ∨ StrandSelectPrior.lost o.gets = true ∨
        StrandSelectPrior.lost o.pays = true) := by
  simp [clean_mem,new,seen,allowed,StrandSelectPrior.prior_iff]

/-- At a visited key the query sees exactly the earlier erasures.
The split also identifies the state after the entire traversal. -/
theorem trace (hit : n ∈ removed) :
    ∃ lo hi, keys removed = lo ++ n :: hi ∧ (∀ x ∈ lo, x < n) ∧ (∀ y ∈ hi, n < y) ∧
      before f start.view removed n = lo.foldl f.erase start.view ∧
      (clean f checkFunds start removed).view =
        hi.foldl f.erase (f.erase (before f start.view removed n) n) := by
  obtain ⟨lo,hi,split⟩ := List.append_of_mem (mem.mpr hit)
  have sort := ordered removed
  rw [split,List.pairwise_append,List.pairwise_cons] at sort
  have smaller : ∀ x ∈ lo, x < n := fun x hx => sort.2.2 x hx n (List.mem_cons_self ..)
  have larger := sort.2.1.1
  have low : lo.filter (· < n) = lo :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (smaller _ hx))
  have high : hi.filter (· < n) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx h => Nat.lt_asymm (larger x hx) (of_decide_eq_true h)
  have value : before f start.view removed n = lo.foldl f.erase start.view := by
    simp [before,split,List.filter_append,low,high]
  refine ⟨lo,hi,split,smaller,larger,value,?_⟩
  rw [clean_view,value,split,List.foldl_append,List.foldl_cons]

end XRPL.FlowCleanup
