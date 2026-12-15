import StateJournal
import InvariantFold
import InvariantCleanup
import InvariantFallback

/-! Six finalizers on one ordered walk of the tentative state table. -/
namespace XRPL.InvariantView
open StateTable (Base Table Command visits run events domain)
open Accounting (Change)
open SHAMap (Key)
open InvariantCleanup (Facts Event typeOK deleteCheck cleanup sweep enforce)
open InvariantDispatch (Scope Pass Check Correct selected)
open InvariantFold (feeOK scan sumOK balances)
open InvariantWords (fits)

structure Context where
  base : Base
  tx : Nat
  rules : Activation.Rules
  authorized : Int

structure Attempt where
  ops : List Command
  table : Table
  lookups : Key → Facts
  remaining : Pass

def changes (x : Context) (t : Attempt) := visits x.base t.table (domain t.ops [])

def records (x : Context) (t : Attempt) : List Event :=
  (events x.base t.table (domain t.ops [])).map fun kc => ⟨kc.2,t.lookups kc.1⟩

def finalize (x : Context) (t : Attempt) (rc fee : Int) : Check → Option Bool
  | .TransactionFeeCheck => some (feeOK fee x.authorized)
  | .AccountRootsNotDeleted => some (deleteCheck x.tx rc (records x t))
  | .AccountRootsDeletedClean => some (cleanup x.rules (records x t))
  | .LedgerEntryTypesMatch => some ((records x t).all typeOK)
  | .XRPBalanceChecks => some (balances (scan (changes x t)))
  | .XRPNotCreated => some (sumOK (scan (changes x t)) fee)
  | k => t.remaining.finalize k

def inspect (x : Context) (t : Attempt) (rc fee : Int) : Pass :=
  {t.remaining with entries := (changes x t).length, finalize := finalize x t rc fee}

structure Ready (x : Context) (t : Attempt) (rc fee : Int) : Prop where
  execution : run x.base t.ops = some t.table
  fresh : t.table.destroyed = 0
  size : (changes x t).length < 2^32
  fields : ∀ c ∈ changes x t, Accounting.bounded c
  feeWidth : fits fee
  authWidth : fits x.authorized
  policy : sweep x.tx rc = true → enforce x.rules = true

variable {x : Context} {t : Attempt} {rc fee : Int} {s : Scope}

theorem records_eq (x : Context) (t : Attempt) :
    (records x t).map Event.edit = changes x t := by
  rw [records,List.map_map]
  exact StateTable.event_changes ..

theorem records_count (x : Context) (t : Attempt) :
    (records x t).length = (changes x t).length := by
  rw [← records_eq,List.length_map]

theorem from_table {b : Option Accounting.Entry} {v : StateCell.Cell} {c : Change}
    (ok : StateCell.Valid b v) (hit : StateCell.visit b v = some c)
    (deleted : c.deleted = true) : c.before.isSome = true := by
  cases v <;> cases hit <;> first | exact ok | contradiction

theorem deleted_before (ok : Ready x t rc fee) (e : Event) (h : e ∈ records x t)
    (deleted : e.edit.deleted = true) : e.edit.before.isSome = true := by
  have mem : e.edit ∈ changes x t := by
    rw [← records_eq]
    exact List.mem_map_of_mem h
  obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp mem
  exact from_table ((StateTable.run_valid ok.execution).1 k) hit deleted

theorem checks (h : Correct s (inspect x t rc fee)) :
    InvariantFold.verdict (changes x t) fee x.authorized = true ∧
    deleteCheck x.tx rc (records x t) = true ∧
    cleanup x.rules (records x t) = true ∧
    (records x t).all typeOK = true := by
  have yes : ∀ k : Check, k ≠ .transaction → finalize x t rc fee k = some true :=
    fun k hk => h.2.2.2 k ((selected s k).mpr (.inl hk))
  refine ⟨?_,Option.some.inj (yes .AccountRootsNotDeleted (by decide)),
    Option.some.inj (yes .AccountRootsDeletedClean (by decide)),
    Option.some.inj (yes .LedgerEntryTypesMatch (by decide))⟩
  simp only [InvariantFold.verdict,Bool.and_eq_true]
  exact ⟨⟨Option.some.inj (yes .TransactionFeeCheck (by decide)),
    Option.some.inj (yes .XRPNotCreated (by decide))⟩,
    Option.some.inj (yes .XRPBalanceChecks (by decide))⟩

theorem accepted (ok : Ready x t rc fee) (h : Correct s (inspect x t rc fee)) :
    Accounting.accepts (changes x t) fee x.authorized = true := by
  obtain ⟨v,d,c,k⟩ := checks h
  have n := ok.size
  have fields : InvariantFold.Fields (changes x t) := ⟨by omega,ok.fields⟩
  apply (InvariantFold.equivalent fields ok.feeWidth ok.authWidth).mpr
  have deleted := InvariantCleanup.clean_entries
    (by rw [records_count]; exact n) (deleted_before ok) k d c ok.policy
  rw [records_eq] at deleted
  exact ⟨v,deleted⟩

def finish (t : Attempt) (f : Int) : Table := {t.table with destroyed := f}
def commands (t : Attempt) (f : Int) : List Command :=
  if f = 0 then t.ops else t.ops ++ [.burn f]

theorem finish_execution (ok : Ready x t rc fee) (h : Correct s (inspect x t rc fee)) :
    run x.base (commands t fee) = some (finish t fee) := by
  obtain ⟨pos,small,_⟩ := (Accounting.accepts_iff ..).mp (accepted ok h)
  have head := ok.execution
  by_cases zero : fee = 0
  · rw [commands,if_pos zero,head,finish,zero,← ok.fresh]
  have last : StateTable.step x.base t.table (.burn fee) = some (finish t fee) := by
    rw [StateTable.burn_iff (StateTable.run_valid head),ok.fresh,Int.zero_add]
    refine ⟨pos,?_,rfl⟩
    unfold Accounting.cap at small
    unfold Arithmetic.hi
    omega
  unfold run at head ⊢
  simp [commands,zero,StateTable.replay_append,head,StateTable.replay,last]

theorem support (t : Attempt) (fee : Int) :
    StateTable.touched (commands t fee) = StateTable.touched t.ops := by
  have aux : ∀ ops : List Command,
      StateTable.touched (ops ++ [.burn fee]) = StateTable.touched ops := by
    intro ops
    induction ops with
    | nil => rfl
    | cons o os ih => cases o <;> simp [StateTable.touched,ih]
  unfold commands
  split <;> simp [aux]

theorem single_burn (ok : Ready x t rc fee) (h : Correct s (inspect x t rc fee)) :
    StateTable.burns (commands t fee) = fee :=
  (StateTable.run_fee (finish_execution ok h)).1.symm

theorem same_journal (x : Context) (t : Attempt) (fee : Int) :
    visits x.base (finish t fee) (domain (commands t fee) []) = changes x t := by
  unfold domain
  rw [support]
  rfl

theorem closed (ok : Ready x t rc fee) (h : Correct s (inspect x t rc fee))
    (extra : List Key) (header : Int) (funds : fee ≤ header) :
    StateJournal.Accepted (domain (commands t fee) extra) x.base header
      (commands t fee) (finish t fee) x.authorized := by
  apply StateJournal.extend (finish_execution ok h)
  · rw [same_journal]; exact accepted ok h
  exact funds

end XRPL.InvariantView
