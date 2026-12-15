import DelegateSet
import CommonStages

/-! Delegate lookup, granular field and flag union, and ordinary permission checks. -/
namespace XRPL.DelegateUtils
open DelegateSet DelegateRegistry
open CommonStages (Permission Early)

def values (old : Option Row) : List Nat := (old.map Row.permissions).getD []

def whole (old : Option Row) (kind : Nat) : Int :=
  if kind+1 ∈ values old then 0 else -85

/-- A fixed enumeration of the unordered set, independent of row order. -/
def granular (old : Option Row) (kind : Nat) : List Nat :=
  (table.map Entry.value).filter (fun v => (values old).contains v && target v == some kind)

def allowedFlags (v : Nat) : Nat := ((lookup v).map Entry.flags).getD 0

def permitted (v field : Nat) : Bool :=
  match lookup v with
  | none => false
  | some p => (p.fields ++ Registry.transactionsCommon.map Template.Spec.code).contains field

def unionFlags (held : List Nat) : Nat :=
  held.foldr (fun v rest => allowedFlags v ||| rest) 0

def sandbox (held : List Nat) (flags : Nat) (fields : List Nat) : Bool :=
  (flags &&& ((2^32-1) ^^^ unionFlags held) == 0) &&
    fields.all (fun k => held.any (fun v => permitted v k))

def observations (old : Option Row) (kind flags : Nat) (fields : List Nat) : Permission :=
  let held := granular old kind
  ⟨old.isSome, whole old kind == 0, hasGranular kind, !held.isEmpty, sandbox held flags fields⟩

def check (d : Option Nat) (old : Option Row) (kind flags : Nat) (fields : List Nat)
    (semantic : Early) : Early :=
  CommonStages.invokeCheckPermission d (observations old kind flags fields) semantic

theorem whole_iff {old : Option Row} {k : Nat} : whole old k = 0 ↔
    ∃ a, old = some a ∧ k+1 ∈ a.permissions := by
  cases old <;> simp [whole, values]

variable {old : Option Row} {v k d flags : Nat} {fields : List Nat} {semantic : Early}

theorem granular_iff : v ∈ granular old k ↔ v ∈ values old ∧ target v = some k := by
  simp only [granular,List.mem_filter,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨p,mem,eq,_⟩ := target_iff.mp h.2
  exact List.mem_map.mpr ⟨p,mem,eq⟩

theorem supported (h : granular old k ≠ []) : hasGranular k = true := by
  obtain ⟨v,mem⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨p,hp,_,tag⟩ := target_iff.mp (granular_iff.mp mem).2
  exact List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr tag⟩

theorem check_iff : check (some d) old k flags fields semantic = .success ↔
    k+1 ∈ values old ∨
      (granular old k ≠ [] ∧ sandbox (granular old k) flags fields = true ∧ semantic = .success) := by
  rw [check,CommonStages.permission_iff]
  have missing : ∀ k, granular none k = [] := by simp [granular,values]
  cases old with
  | none => simp [observations,missing,whole,values]
  | some a =>
    by_cases empty : granular (some a) k = []
    · simp [observations,empty,whole]
    · simp [observations,empty,whole,supported empty, ← List.isEmpty_iff]

theorem granular_unique (old : Option Row) (k : Nat) : (granular old k).Nodup := by
  exact List.Pairwise.filter _ size.2.2.2

theorem union_iff {i : Nat} {held : List Nat} :
    (unionFlags held).testBit i = true ↔
      ∃ v ∈ held, (allowedFlags v).testBit i = true := by
  induction held with
  | nil => simp [unionFlags]
  | cons x xs ih =>
    change (allowedFlags x ||| unionFlags xs).testBit i = true ↔ _
    simp [Nat.testBit_or,ih]

theorem mask_iff {u : Nat} (bounded : flags < 2^32) :
    flags &&& ((2^32-1) ^^^ u) = 0 ↔
    ∀ i, flags.testBit i = true → u.testBit i = true := by
  have bound : ∀ i, flags.testBit i = true → i < 32 := by
    intro i h
    by_cases out : i < 32
    · exact out
    exfalso
    have small : flags < 2^i := Nat.lt_of_lt_of_le bounded
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt out))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow small).symm.trans h)
  constructor
  · intro ok i hi
    have bit := congrArg (fun n => Nat.testBit n i) ok
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one] at bit
    simpa [hi,bound i hi] using bit
  · intro ok
    apply Nat.eq_of_testBit_eq
    intro i
    cases h : flags.testBit i
    · simp [Nat.testBit_and,h]
    · simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
      simp [bound i h,h,ok i h]

theorem sandbox_iff {held : List Nat} (bounded : flags < 2^32) :
    sandbox held flags fields = true ↔
      (∀ i, flags.testBit i = true → ∃ v ∈ held, (allowedFlags v).testBit i = true) ∧
      (∀ c ∈ fields, ∃ v ∈ held, permitted v c = true) := by
  simp only [sandbox,Bool.and_eq_true,beq_iff_eq,mask_iff bounded,
    union_iff,List.all_eq_true,List.any_eq_true]


end XRPL.DelegateUtils
