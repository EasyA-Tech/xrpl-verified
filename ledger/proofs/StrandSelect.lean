import Std

/-! StrandFlow.h 513–619. A strand index identifies a non-null source slot.
Quality is represented by its raw encoded cost, smaller being better. -/
namespace XRPL.StrandSelect

abbrev Quality := Nat → Option Nat

def allows (limit upper : Option Nat) : Bool :=
  match limit with
  | none => true
  | some n => upper.any (fun q => q ≤ n)

def keep (quality : Quality) (limit : Option Nat) (s : Nat) : Bool :=
  (quality s).isSome && allows limit (quality s)

def cost (quality : Quality) (s : Nat) : Nat := (quality s).getD 0

def order (quality : Quality) (a b : Nat) : Bool :=
  decide (cost quality a ≤ cost quality b)

def activate (quality : Quality) (limit : Option Nat) (next : List Nat) : List Nat :=
  if next.length > 1 then (next.filter (keep quality limit)).mergeSort (order quality)
  else next

structure Active where
  cur : List Nat
  next : List Nat
  deriving DecidableEq, Repr

def init (xs : List Nat) : Active := ⟨[],xs⟩
def start (q : Quality) (l : Option Nat) (x : Active) : Active := ⟨activate q l x.next,[]⟩
def get (x : Active) (i : Nat) : Option Nat := x.cur[i]?
def size (x : Active) : Nat := x.cur.length
def push (x : Active) (s : Nat) : Active := { x with next := x.next ++ [s] }
def rest (x : Active) (i : Nat) : Active := { x with next := x.next ++ x.cur.drop i }

variable {q : Quality} {l : Option Nat} {xs : List Nat} {s : Nat}

theorem singleton : activate q l [s] = [s] := rfl
theorem empty : activate q l [] = [] := rfl

theorem allows_iff {a : Option Nat} :
    allows l a = true ↔ l = none ∨ ∃ u v, l = some u ∧ a = some v ∧ v ≤ u := by
  cases l <;> cases a <;> simp [allows]

theorem keep_iff : keep q l s = true ↔ ∃ n, q s = some n ∧ ∀ b, l = some b → n ≤ b := by
  cases h : q s <;> cases l <;> simp [keep,allows,h]

theorem perm (multi : 1 < xs.length) :
    (activate q l xs).Perm (xs.filter (keep q l)) := by
  rw [activate,if_pos multi]
  exact List.mergeSort_perm _ _

theorem mem (multi : 1 < xs.length) :
    s ∈ activate q l xs ↔ s ∈ xs ∧ ∃ n, q s = some n ∧ ∀ b, l = some b → n ≤ b := by
  rw [(perm multi).mem_iff,List.mem_filter,keep_iff]

theorem subset : activate q l xs ⊆ xs := by
  by_cases h : 1 < xs.length
  · exact fun _ hs => ((mem h).mp hs).1
  simp [activate,h]

theorem length_le : (activate q l xs).length ≤ xs.length := by
  by_cases h : 1 < xs.length
  · rw [(perm h).length_eq]
    exact List.length_filter_le _ _
  simp [activate,h]

theorem nodup (h : xs.Nodup) : (activate q l xs).Nodup := by
  by_cases m : 1 < xs.length
  · exact (perm m).nodup_iff.mpr (h.sublist List.filter_sublist)
  simpa [activate,m] using h

theorem trans (q : Quality) (a b c : Nat) :
    order q a b = true → order q b c = true → order q a c = true := by
  simp only [order,decide_eq_true_eq]
  omega

theorem total (q : Quality) (a b : Nat) : (order q a b || order q b a) = true := by
  simp only [order,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem sorted : (activate q l xs).Pairwise (fun a b => cost q a ≤ cost q b) := by
  rw [activate]
  split
  · simpa only [order,decide_eq_true_eq] using
      List.sorted_mergeSort (trans q) (total q) (xs.filter (keep q l))
  next h =>
    rw [List.pairwise_iff_getElem]
    intros
    omega

theorem best {ys : List Nat} (multi : 1 < xs.length)
    (head : activate q l xs = s :: ys) :
    ∃ a, q s = some a ∧ (∀ b, l = some b → a ≤ b) ∧
      ∀ t ∈ xs, keep q l t = true → ∀ b, q t = some b → a ≤ b := by
  have hs : s ∈ activate q l xs := by simp [head]
  obtain ⟨_,a,ha,ok⟩ := (mem multi).mp hs
  refine ⟨a,ha,ok,?_⟩
  intro t ht kept b hb
  have here := (mem (q := q) (l := l) multi).mpr ⟨ht,keep_iff.mp kept⟩
  have bound := sorted (xs := xs) (q := q) (l := l)
  rw [head,List.pairwise_cons] at bound
  rw [head,List.mem_cons] at here
  have le : cost q s ≤ cost q t := by
    rcases here with rfl | inside
    · exact Nat.le_refl _
    exact bound.1 t inside
  simpa [cost,ha,hb] using le

theorem tied_order (n : Nat) (ys : List Nat) :
    (ys.filter (fun t => q t == some n)).Pairwise (fun a b => order q a b = true) := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    rw [List.filter_cons]
    split
    next eq =>
      refine List.pairwise_cons.mpr ⟨?_,ih⟩
      intro z hz
      have a := beq_iff_eq.mp eq
      have b := beq_iff_eq.mp (List.mem_filter.mp hz).2
      simp [order,cost,a,b]
    exact ih

/-- Stable order, including repeated slots. The entire tied subsequence
survives in its original order after the eligibility filter. -/
theorem stable (multi : 1 < xs.length) (n : Nat) :
    (activate q l xs).filter (fun t => q t == some n) =
    (xs.filter (keep q l)).filter (fun t => q t == some n) := by
  let p := fun t => q t == some n
  let ys := xs.filter (keep q l)
  have sub : (ys.filter p).Sublist (activate q l xs) := by
    rw [activate,if_pos multi]
    exact List.sublist_mergeSort (trans q) (total q) (tied_order n ys) List.filter_sublist
  have sub' := sub.filter p
  have once : (ys.filter p).filter p = ys.filter p := by simp [List.filter_filter]
  rw [once] at sub'
  exact (sub'.eq_of_length ((perm multi).filter p).length_eq.symm).symm

theorem stable_allowed (n : Nat) (gate : allows l (some n) = true) :
    (activate q l xs).filter (fun t => q t == some n) = xs.filter (fun t => q t == some n) := by
  by_cases m : 1 < xs.length
  · rw [stable m,List.filter_filter]
    apply congrArg (fun p => xs.filter p)
    funext t
    by_cases h : q t = some n
    · simp [keep,h,gate]
    simp [h]
  simp [activate,m]

theorem get_none {x : Active} {i : Nat} : get x i = none ↔ size x ≤ i :=
  List.getElem?_eq_none_iff

theorem rest_off {x : Active} {i : Nat} (off : size x ≤ i) : rest x i = x := by
  simp [rest,List.drop_eq_nil_of_le (show x.cur.length ≤ i from off)]

/-- An active winner followed by all untried candidates has the same
next queue as a retry beginning at the winner. -/
theorem rest_push {x : Active} {i : Nat} (hit : get x i = some s) :
    rest (push x s) (i+1) = rest x i := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  simp only [rest,push,List.append_assoc,List.singleton_append]
  rw [List.drop_eq_getElem_cons h]

theorem retry {x : Active} {i : Nat} :
    (rest (start q l x) i).next = (activate q l x.next).drop i := rfl

theorem no_renewal {x : Active} {i : Nat} :
    (rest (start q l x) i).next ⊆ x.next := by
  rw [retry]
  exact List.Subset.trans (List.drop_sublist _ _).subset subset

end XRPL.StrandSelect
