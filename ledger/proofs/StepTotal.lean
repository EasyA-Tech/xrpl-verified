import BookStepLimits

/-! Nonnegative XRP/MPT totals. Checked additions over a sorted
    multiset agree with unbounded arithmetic precisely below 2^63. -/
namespace XRPL.StepTotal
open BookStep (Call Amounts)

def fits (n : Nat) := n < 2^63
def add (m n : Nat) := if m+n < 2^63 then some (m+n) else none
def accumulate (m : Nat) : List Nat → Option Nat
  | [] => some m
  | a::xs => (add m a).bind (fun z => accumulate z xs)
def sum : List Nat → Option Nat
  | [] => some 0
  | a::xs => accumulate a xs

def tally (es : List Call) : Amounts :=
  ⟨(es.map (fun a => a.step.pay)).sum,(es.map (fun a => a.step.get)).sum⟩

def plus (x y : Amounts) : Amounts := ⟨x.pay + y.pay,x.get + y.get⟩
def valid (x : Amounts) := fits x.pay ∧ fits x.get

theorem perm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ig => exact ih.trans ig

theorem fold (m : Nat) (xs : List Nat) (bound : fits m) :
    accumulate m xs = if m + xs.sum < 2^63 then some (m+xs.sum) else none := by
  induction xs generalizing m with
  | nil => simp [accumulate,show m < 2^63 from bound]
  | cons a xs ih =>
    by_cases room : m+a < 2^63
    · rw [accumulate,add,if_pos room,Option.some_bind,ih _ room,List.sum_cons,Nat.add_assoc]
    rw [accumulate,add,if_neg room,Option.none_bind,List.sum_cons,if_neg (by omega)]

theorem exact (xs : List Nat) (bounds : ∀ i ∈ xs, fits i) :
    sum xs = if xs.sum < 2^63 then some xs.sum else none := by
  cases xs with
  | nil => rfl
  | cons a xs => exact fold a xs (bounds _ List.mem_cons_self)

theorem sorted (xs : List Nat) (bounds : ∀ i ∈ xs, fits i) :
    sum xs.mergeSort = if xs.sum < 2^63 then some xs.sum else none := by
  have p := List.mergeSort_perm xs (fun a b => decide (a ≤ b))
  rw [exact _ (fun i h => bounds i (p.mem_iff.mp h)),perm p]

theorem dry (xs : List Nat) (bounds : ∀ i ∈ xs, fits i) :
    sum xs.mergeSort = none ↔ 2^63 ≤ xs.sum := by
  rw [sorted xs bounds]
  split <;> simp_all

theorem extend (es : List Call) (a : Call) : tally (a::es) = plus (tally es) a.step := by
  simp [tally,plus,Nat.add_comm]

theorem reordered {es fs : List Call} (p : es.Perm fs) : tally es = tally fs := by
  unfold tally
  rw [perm (p.map (fun a => a.step.pay)),perm (p.map (fun a => a.step.get))]

end XRPL.StepTotal
