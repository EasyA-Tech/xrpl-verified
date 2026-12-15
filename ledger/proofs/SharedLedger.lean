import EscrowCount
import CheckTrace

/-! Two native object families sharing an account map and directory projection. -/
namespace XRPL.SharedLedger
open SHAMap
open EscrowTrace (Scheme)

structure Ledger where
  accounts : Nat → Option RootCodec.Row
  checks : Key → Option CheckRules.Check
  escrows : Key → Option EscrowRules.Entry
  dirs : Nat → Key → Option Nat
  approved : Nat → Nat → Bool

def checksView (s : Ledger) : CheckLedger.Ledger := ⟨s.accounts,s.checks,s.dirs⟩

def escrowView (s : Ledger) : EscrowLedger.Ledger := ⟨s.accounts,s.escrows,s.dirs,s.approved⟩

def setChecks (s : Ledger) (v : CheckLedger.Ledger) : Ledger :=
  {s with accounts := v.accounts, checks := v.checks, dirs := v.dirs}

def setEscrows (s : Ledger) (v : EscrowLedger.Ledger) : Ledger :=
  {s with accounts := v.accounts, escrows := v.escrows, dirs := v.dirs, approved := v.approved}

inductive Action where
  | check (a : CheckTrace.Action)
  | escrow (a : EscrowTrace.Action)

def run (p : Scheme) (s : Ledger) : Action → Ledger
  | .check a => setChecks s (CheckTrace.run p.index (checksView s) a).state
  | .escrow a => setEscrows s (EscrowTrace.run p (escrowView s) a).state

def final (p : Scheme) (s : Ledger) : List Action → Ledger
  | [] => s
  | a :: as => final p (run p s a) as

def code (p : Scheme) (s : Ledger) : Action → Int
  | .check a => (CheckTrace.run p.index (checksView s) a).code
  | .escrow a => (EscrowTrace.run p (escrowView s) a).code

def slot (p : Scheme) : Action → Key
  | .check a => CheckTrace.id p.index a
  | .escrow (.issue _ t n _ _ _) => EscrowRules.key p.index ⟨t.src,n⟩
  | .escrow (.close _ a) => EscrowRules.key p.index (EscrowLedger.target a)

def creates : Action → Bool
  | .check (.issue ..) | .escrow (.issue ..) => true
  | _ => false

theorem check_run (p : Scheme) (s : Ledger) (a : CheckTrace.Action) :
    checksView (run p s (.check a)) = (CheckTrace.run p.index (checksView s) a).state := rfl

theorem escrow_run (p : Scheme) (s : Ledger) (a : EscrowTrace.Action) :
    escrowView (run p s (.escrow a)) = (EscrowTrace.run p (escrowView s) a).state := rfl

theorem same_escrows (p : Scheme) (s : Ledger) (a : CheckTrace.Action) :
    (run p s (.check a)).escrows = s.escrows := rfl

theorem same_checks (p : Scheme) (s : Ledger) (a : EscrowTrace.Action) :
    (run p s (.escrow a)).checks = s.checks := rfl

theorem unchanged {p : Scheme} {s : Ledger} {a : Action} (failure : code p s a ≠ 0) :
    run p s a = s := by
  cases a with
  | check a =>
    simp only [code,CheckTrace.run,CheckLedger.commit_code] at failure
    rw [run,CheckTrace.failed failure]
    rfl
  | escrow a =>
    simp only [code] at failure
    rw [run,EscrowTrace.unchanged failure]
    rfl

theorem append (p : Scheme) (s : Ledger) (xs ys : List Action) :
    final p s (xs ++ ys) = final p (final p s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (run p s a)

theorem check_trace (p : Scheme) (s : Ledger) (as : List CheckTrace.Action) :
    final p s (as.map Action.check) =
      setChecks s (CheckTrace.final p.index (checksView s) as) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,final,ih]
    rfl

theorem escrow_trace (p : Scheme) (s : Ledger) (as : List EscrowTrace.Action) :
    final p s (as.map Action.escrow) =
      setEscrows s (EscrowTrace.final p (escrowView s) as) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,final,ih]
    rfl

#print axioms check_run
#print axioms escrow_run
#print axioms unchanged
#print axioms check_trace
#print axioms escrow_trace

end XRPL.SharedLedger
