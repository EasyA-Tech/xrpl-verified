import DelegateUtils
import GateDispatch

/-! Apply the delegated permission check to the same source and delegate
    used for ordinary dispatch. The table is a projection of keylet::delegate. -/
namespace XRPL.DelegateGrant
open DelegateSet (Row)
open GateDispatch (Request Calls)
open CommonStages (Early)

abbrev Table := Nat → Nat → Option Row

def lookup (t : Table) (source : Nat) (d : Option Nat) : Option Row := d.bind (t source)

def allows (t : Table) (source : Nat) (d : Option Nat) (kind : Nat) :=
  ∀ a, d = some a → ∃ row, t source a = some row ∧ kind + 1 ∈ row.permissions

def permission (t : Table) (q : Request) (fields : List Nat) (semantic : Early) : Early :=
  let x := q.tx
  DelegateUtils.check x.delegate (lookup t x.src x.delegate) x.kind x.flags fields semantic

/-- Check ordinary preflight and then the permission part of preclaim.
    Used only for whole-only types, on which the last two arguments to
    permission cannot influence its result. -/
def check (t : Table) (r : Activation.Rules) (q : Request) (c : Calls) : Int :=
  let flight := GateDispatch.check r q c
  if flight = 0 then CommonStages.code (permission t q [] .success) else flight

variable {t : Table} {src k a : Nat} {d : Option Nat} {r : Activation.Rules}
  {q : Request} {c : Calls} {fields : List Nat} {semantic : Early}

theorem allows_some : allows t src (some a) k ↔
    ∃ row, t src a = some row ∧ k+1 ∈ row.permissions := by
  simp [allows]

theorem allows_none : allows t src none k := by simp [allows]

theorem allows_mem : allows t src d k ↔ d = none ∨
    k+1 ∈ DelegateUtils.values (lookup t src d) := by
  cases d with
  | none => simp [allows]
  | some a =>
    rw [allows_some]
    cases h : t src a <;> simp [DelegateUtils.values,lookup,h]

theorem whole_check (only : DelegateRegistry.hasGranular q.tx.kind = false) :
    permission t q fields semantic = .success ↔ allows t q.tx.src q.tx.delegate q.tx.kind := by
  unfold permission
  dsimp only
  cases h : q.tx.delegate with
  | none => exact iff_of_true rfl allows_none
  | some a =>
    rw [allows_some,DelegateUtils.check,CommonStages.permission_iff]
    cases hit : t q.tx.src a <;>
      simp [DelegateUtils.observations,only,lookup,hit,DelegateUtils.whole,DelegateUtils.values]

theorem independent (only : DelegateRegistry.hasGranular q.tx.kind = false) :
    permission t q fields semantic = permission t q [] .success := by
  unfold permission
  dsimp only
  cases h : q.tx.delegate with
  | none => rfl
  | some a =>
    cases hit : t q.tx.src a with
    | none => simp [lookup,hit,DelegateUtils.check,CommonStages.invokeCheckPermission,
        CommonStages.checkPermission,DelegateUtils.observations]
    | some b =>
      by_cases ok : q.tx.kind+1 ∈ b.permissions <;>
        simp [lookup,hit,DelegateUtils.check,CommonStages.invokeCheckPermission,
          CommonStages.checkPermission,DelegateUtils.observations,only,
          DelegateUtils.whole,DelegateUtils.values,ok]

theorem check_iff (only : DelegateRegistry.hasGranular q.tx.kind = false) :
    check t r q c = 0 ↔ GateDispatch.check r q c = 0 ∧
      allows t q.tx.src q.tx.delegate q.tx.kind := by
  by_cases h : GateDispatch.check r q c = 0 <;>
    simp [check,h,CommonStages.code_zero,whole_check only]

theorem delegated (only : DelegateRegistry.hasGranular q.tx.kind = false)
    (regular : Activation.change q.tx.kind = false) (sent : q.tx.delegate = some a)
    (pass : check t r q c = 0) :
    Activation.Active r AmendmentTable.featurePermissionDelegationV1_1.id ∧ a ≠ q.tx.src ∧
      ∃ row, t q.tx.src a = some row ∧ q.tx.kind+1 ∈ row.permissions := by
  obtain ⟨flight,allow⟩ := (check_iff only).mp pass
  rw [sent,allows_some] at allow
  obtain ⟨_,_,branch⟩ := GateDispatch.check_iff.mp flight
  rw [regular] at branch
  have called := (branch.resolve_left (fun h => Bool.false_ne_true h.1)).2.2.2
  have stage := ((CommonFlight.invoke_iff ..).mp called).2.2.1
  have access := ((CommonFlight.preflight1_iff ..).mp stage).1
  obtain ⟨live,other,_⟩ := (CommonFlight.delegation_iff ..).mp access a sent
  exact ⟨Activation.enabled_iff.mp live,other,allow⟩

end XRPL.DelegateGrant
