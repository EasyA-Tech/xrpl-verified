import JointMPT

/-! Definedness of the confidential visitor's int64 additions and
    subtractions, including prefixes within a single ledger callback. -/
namespace XRPL.MPTSecretArithmetic
open MPTFacts
open MPTIndex (Issue)
open Activation (Rules)
open MPTSecretScan
open MPTSecretScan.Metric
open Arithmetic (fits lo hi checkedAdd checkedSub expected)
open InvariantMPTBalance (cap)

def metrics : List Metric := [publicValue,confidentialValue,outstanding]

def operation (s : Cursor) (i : Item) (m : Metric) :=
  let n := (s.entry (MPTSecretScan.id i)).amount m
  let v := clamp (field i m)
  if debit i then checkedSub n v else checkedAdd n v

def fitsStep (s : Cursor) (i : Item) := metrics.all fun m => (operation s i m).isSome

def checked (r : Rules) (s : Cursor) : List Item → Option Cursor
  | [] => some s
  | i :: xs => if fitsStep s i then checked r (record r s i) xs else none

def Bounded (s : Cursor) := ∀ k m, fits ((s.entry k).amount m)

def Safe (s : Cursor) (xs : List Item) :=
  ∀ first rest, xs = first ++ rest →
    ∀ k m, fits ((s.entry k).amount m + net k m first)

def Defined (xs : List Item) := Safe {} xs

def weight (k : Issue) (m : Metric) (sub : Bool) (i : Item) : Int :=
  if MPTSecretScan.id i == k && debit i == sub then clamp (field i m) else 0

def sum (k : Issue) (m : Metric) (sub : Bool) (xs : List Item) :=
  (xs.map (weight k m sub)).sum

variable {r : Rules} {s : Cursor} {i : Item} {xs : List Item}

theorem metric_all (m : Metric) : m ∈ metrics := by cases m <;> decide

theorem empty : Bounded {} := by intro _ _; exact (show fits 0 by decide)

theorem init (ok : Safe s xs) : Bounded s := by
  intro k m
  simpa only [net_nil,Int.add_zero] using ok [] xs rfl k m

theorem valid_step (ok : Bounded s) (i : Item) (m : Metric) :
    operation s i m = expected ((step r (s.entry (MPTSecretScan.id i)) i).amount m) := by
  cases h : debit i <;> simp [operation,step,h,Arithmetic.checkedAdd_exact (ok _ _),
    Arithmetic.checkedSub_exact (ok _ _)]

theorem evaluates (ok : Bounded s) :
    fitsStep s i = true ↔ Bounded (record r s i) := by
  have exactFit (x : Int) : (expected x).isSome = true ↔ fits x := by
    by_cases h : fits x
    · rw [expected,if_pos h]; exact iff_of_true rfl h
    · rw [expected,if_neg h]; exact iff_of_false (by decide) h
  rw [fitsStep,List.all_eq_true]
  simp only [valid_step (r := r) ok,exactFit]
  constructor
  · intro good k m
    rw [record]
    dsimp
    split
    · next same =>
      rw [← beq_iff_eq.mp same]
      exact good m (metric_all m)
    · exact ok _ _
  · intro good m _
    simpa only [record,beq_self_eq_true,if_true] using good (MPTSecretScan.id i) m

theorem safe_cons (r : Rules) :
    Safe s (i :: xs) ↔ Bounded s ∧ Safe (record r s i) xs := by
  constructor
  · intro good
    refine ⟨init good,?_⟩
    intro first rest eq k m
    have prop := good (i::first) rest (by rw [eq]; rfl) k m
    rw [net_cons,← Int.add_assoc] at prop
    rw [stored]; exact prop
  · rintro ⟨before,after⟩ first rest eq k m
    cases first with
    | nil => simpa only [net_nil,Int.add_zero] using before k m
    | cons j first =>
      obtain ⟨rfl,yes⟩ := List.cons.inj eq
      rw [net_cons,← Int.add_assoc]
      specialize after first rest yes k m
      rw [stored] at after
      exact after

theorem successful (ok : Safe s xs) : checked r s xs = some (scan r xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨before,after⟩ := (safe_cons r).mp ok
    rw [checked,if_pos ((evaluates before).mpr (init after))]
    exact ih after

theorem checked_iff (start : Bounded s) :
    (checked r s xs).isSome = true ↔ Safe s xs := by
  refine ⟨?_,fun ok => by rw [successful ok]; rfl⟩
  induction xs generalizing s with
  | nil =>
    intro _ first rest eq k m
    rw [(List.append_eq_nil_iff.mp eq.symm).1,net_nil,Int.add_zero]
    exact start k m
  | cons i xs ih =>
    rw [checked,safe_cons r]
    split
    · next h => exact fun yes => ⟨start,ih ((evaluates start).mp h) yes⟩
    · simp

theorem final_fits (ok : Safe s xs) : Bounded (scan r xs s) := by
  intro k m
  rw [scanned]
  exact ok xs [] (by simp) k m

theorem piece_eq (k : Issue) (m : Metric) (i : Item) :
    piece k m i = weight k m false i - weight k m true i := by
  cases same : MPTSecretScan.id i == k <;> cases b : debit i <;>
    simp only [piece,weight,same,b] <;> simp

theorem sum_cons (k : Issue) (m : Metric) (sub : Bool) (i : Item) (xs : List Item) :
    sum k m sub (i::xs) = weight k m sub i + sum k m sub xs := by simp [sum]

theorem sum_append (k : Issue) (m : Metric) (sub : Bool) (xs ys : List Item) :
    sum k m sub (xs ++ ys) = sum k m sub xs + sum k m sub ys := by
  induction xs with
  | nil => simp [sum]
  | cons i xs ih => rw [List.cons_append,sum_cons,sum_cons,ih,Int.add_assoc]

theorem sum_nonnegative (k : Issue) (m : Metric) (sub : Bool) (xs : List Item) :
    0 ≤ sum k m sub xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons i xs ih =>
    rw [sum_cons]
    apply Int.add_nonneg _ ih
    unfold weight
    split
    · exact (clamp_range _).1
    · exact Int.le_refl 0

theorem difference (k : Issue) (m : Metric) (xs : List Item) :
    net k m xs = sum k m false xs - sum k m true xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [net_cons,piece_eq,ih,sum_cons,sum_cons]; omega

theorem prefix_bound (k : Issue) (m : Metric) (first rest : List Item) :
    -sum k m true (first ++ rest) ≤ net k m first ∧
    net k m first ≤ sum k m false (first ++ rest) := by
  rw [sum_append,sum_append,difference]
  have := sum_nonnegative k m true first
  have := sum_nonnegative k m true rest
  have := sum_nonnegative k m false first
  have := sum_nonnegative k m false rest
  omega

theorem sufficient (room : ∀ k m sub, sum k m sub xs ≤ (cap : Int)) : Defined xs := by
  intro first rest eq k m
  have b := prefix_bound k m first rest
  rw [← eq] at b
  have p := room k m true
  have q := room k m false
  unfold cap at p q
  change fits (0 + net k m first)
  unfold fits lo hi
  omega

end XRPL.MPTSecretArithmetic
