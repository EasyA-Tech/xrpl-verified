import InvariantWords
import JointJournal

/-! Iterate the three extracted accounting contracts and relate their final
    results to the mathematical accounting predicate for any finite journal. -/
namespace XRPL.InvariantFold
open Accounting (Change visit bounded cap accepts clean balancesOK intermediatesSafe inRange128)
open InvariantWords InvariantTerms

structure Cursor where
  sum : Acc
  bad : Bool

def push (s : Cursor) (c : Change) : Cursor :=
  ⟨observe c s.sum,!(check c s.bad)⟩

def scan (cs : List Change) := cs.foldl push ⟨0,false⟩

def feeOK (f a : Int) := inv_fee (word f) (word a) == 1
def sumOK (s : Cursor) (f : Int) := inv_net s.sum (word f) == 1
def balances (s : Cursor) := !s.bad
def verdict (cs : List Change) (f a : Int) :=
  feeOK f a && sumOK (scan cs) f && balances (scan cs)

structure Fields (cs : List Change) : Prop where
  size : cs.length < 2^64
  bounds : ∀ c ∈ cs, bounded c

variable {cs : List Change} {v f a : Int}

theorem fold (admissible : ∀ c ∈ cs, bounded c) (v : Int) (bad : Bool) :
    cs.foldl push ⟨wide v,bad⟩ =
      ⟨wide (visit v cs),!(!bad && cs.all balancesOK)⟩ := by
  induction cs generalizing v bad with
  | nil => simp [visit]
  | cons c cs ih =>
    have h := admissible c List.mem_cons_self
    rw [List.foldl_cons,push,step h,account_test h,
        ih (fun _ m => admissible _ (List.mem_cons_of_mem c m))]
    simp [visit,Bool.and_assoc]

theorem scanned (h : Fields cs) :
    scan cs = ⟨wide (visit 0 cs),!(cs.all balancesOK)⟩ := by
  simpa [scan,wide] using fold h.bounds 0 false

theorem final_safe (h : intermediatesSafe v cs) : inRange128 (visit v cs) := by
  induction cs generalizing v with
  | nil => exact h
  | cons c cs ih => exact ih h.2.2

theorem exact (h : Fields cs) :
    (scan cs).sum.toInt = visit 0 cs ∧ balances (scan cs) = cs.all balancesOK := by
  rw [scanned h]
  exact ⟨exact_wide (final_safe (Accounting.accumulator_safe cs h.size h.bounds)),
    Bool.not_not _⟩

theorem verdict_iff (h : Fields cs) (feeWidth : fits f) (authWidth : fits a) :
    verdict cs f a = true ↔
      (0 ≤ f ∧ f < cap ∧ f ≤ a) ∧ (visit 0 cs ≤ 0 ∧ -visit 0 cs = f) ∧
        cs.all balancesOK = true := by
  have limit := final_safe (Accounting.accumulator_safe cs h.size h.bounds)
  simp only [verdict,feeOK,sumOK,balances,Bool.not_not,scanned h,Bool.and_eq_true,
    beq_iff_eq,fee feeWidth authWidth,net limit feeWidth,and_assoc]

theorem equivalent (h : Fields cs) (feeWidth : fits f) (authWidth : fits a) :
    accepts cs f a = true ↔ verdict cs f a = true ∧ cs.all clean = true := by
  rw [verdict_iff h feeWidth authWidth]
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem balanced (h : Fields cs) (feeWidth : fits f) (authWidth : fits a)
    (accepted : verdict cs f a = true) (terminal : cs.all clean = true) :
    Accounting.total (Accounting.newEntries cs) + f = Accounting.total (Accounting.oldEntries cs) :=
  ((Accounting.accepts_iff ..).mp ((equivalent h feeWidth authWidth).mpr
    ⟨accepted,terminal⟩)).2.2.2.1

open JointJournal (changes slots Valid)
open EscrowTrace (Roster Scheme)
open NativeMix (World)

theorem mixed {p : Scheme} {r : Roster} {s t : World}
    (m : NativeMoves.Move p r s f t) (src : Valid r s) (dst : Valid r t)
    (room : (slots r).length < 2^64) (limit : f < cap) (auth : f ≤ a) (fit : fits a) :
    verdict (changes s t (slots r)) f a = true := by
  have fitF : fits f := by
    have n := (NativeMoves.ledger m).1
    unfold Accounting.cap at limit
    unfold fits
    omega
  have fields : Fields (changes s t (slots r)) :=
    ⟨Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) room,
      fun _ hm => (JointJournal.entries src dst hm).2.2⟩
  exact ((equivalent fields fitF fit).mp (JointJournal.valid_move m src dst limit auth)).1

inductive Checked (r : Roster) :
    World → List Int → List Int → World → Prop where
  | nil (s : World) : Checked r s [] [] s
  | cons {s t u : World} {fee budget : Int} {fs budgets : List Int}
      (ok : verdict (changes s t (slots r)) fee budget = true)
      (tail : Checked r t fs budgets u) : Checked r s (fee::fs) (budget::budgets) u

theorem path {p : Scheme} {r : Roster} {s t : World} {fs budgets : List Int}
    (h : JointJournal.ValidPath p r s fs budgets t)
    (room : (slots r).length < 2^64) (fit : ∀ x ∈ budgets, fits x) :
    Checked r s fs budgets t := by
  induction h with
  | empty => exact .nil _
  | next m limit auth src more ih =>
    exact .cons (mixed m src (JointJournal.sides more).1 room limit auth (fit _ List.mem_cons_self))
      (ih fun _ hx => fit _ (List.mem_cons_of_mem _ hx))

theorem example_checked :
    Checked NativeExample.roster NativeExample.start [0,0,2,0,0,0,0] [0,0,2,0,0,0,0] NativeExample.s7 :=
  path JointJournal.example_path (by decide) (by simp [fits])

end XRPL.InvariantFold
