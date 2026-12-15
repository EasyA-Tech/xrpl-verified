import Batch
import Memo
import PathSet

/-! Success of the composed local checks on *decoded* transactions.
    Observation functions are supplied by typed decoders. Serialized size
    is the measured outer size only, as in the SerialIter constructor. -/
namespace XRPL.LocalChecks
open Template Nested

structure Data where
  mpt : Field → Bool
  payload : Memo.Payload
  paths : Field → PathSet.Paths

def pseudo (k : Nat) := k == 100 || k == 101 || k == 102

def accounts (xs : List Field) :=
  xs.all (fun f => if f.code / 65536 = 8 then !f.isDefault else true)

def base (d : Data) (k : Nat) (xs : List Node) : Bool :=
  (Decoded.check false k xs d.mpt).isSome &&
  Memo.check xs d.payload &&
  accounts (xs.map top) && !(pseudo k) &&
  PathSet.check (xs.map top) d.paths

def localChecks (d : Data) (k : Nat) (xs : List Node) : Bool :=
  base d k xs && Batch.check (base d) k xs

def read (d : Data) (size : Nat) (xs : List Node) : Option Nat := do
  if size < 32 || 918744 < size then none else
    let k ← MptCheck.typeIn (xs.map top)
    if localChecks d k xs then some k else none

/-- A declarative predicate on one decoded object. -/
def Body (d : Data) (k : Nat) (xs : List Node) : Prop :=
  (∀ n ∈ xs, (∀ depth y, AtDepth n depth y → depth ≤ 10) ∧
    ∀ y, Reaches n y → Local y) ∧
  (∃ f ∈ Registry.transactions, f.kind = k ∧ Accepts f.fields (xs.map top)) ∧
  MptCheck.typeIn (xs.map top) = some k ∧
  (∀ f ∈ xs.map top, f.code ∈ MptTable.typed → d.mpt f = true →
    (k,f.code) ∈ MptTable.supported) ∧
  (∀ n ∈ xs, (top n).code = Memo.memos → Memo.GoodArray d.payload n) ∧
  (∀ f ∈ xs.map top, f.code / 65536 = 8 → f.isDefault = false) ∧
  k ∉ [100,101,102] ∧
  (∀ f ∈ xs.map top, f.code = PathSet.code → ∀ p ∈ d.paths f, ∀ t ∈ p, t ≠ 0)

def Valid (d : Data) (k : Nat) (xs : List Node) : Prop :=
  Body d k xs ∧ (Batch.contents Batch.raw xs).length ≤ 8 ∧
  (Batch.contents Batch.signers xs).length ≤ 24 ∧
  ∀ n ∈ Batch.contents Batch.raw xs, ∃ t, t ≠ Batch.batch ∧ Body d t (children n)

variable {d : Data} {k size : Nat} {xs : List Node} {fs : List Field}

theorem accounts_iff : accounts fs = true ↔
    ∀ f ∈ fs, f.code / 65536 = 8 → f.isDefault = false := by
  rw [accounts,List.all_eq_true]
  constructor
  · intro all f mem eq
    simpa [eq] using all f mem
  intro all f mem
  by_cases h : f.code / 65536 = 8
  · simp [h,all f mem h]
  simp [h]

theorem pseudo_iff : pseudo k = false ↔ k ∉ [100,101,102] := by
  simp [pseudo,and_assoc]

theorem decoded (ok : base d k xs = true) :
    ∃ out, Decoded.check false k xs d.mpt = some out := by
  simp only [base,Bool.and_eq_true] at ok
  exact Option.isSome_iff_exists.mp ok.1.1.1.1

theorem base_iff : base d k xs = true ↔ Body d k xs := by
  simp only [base,Bool.and_eq_true,Option.isSome_iff_exists,Decoded.exact_iff,
    Nested.check_iff,Memo.check_iff,accounts_iff,Bool.not_eq_true',pseudo_iff,
    PathSet.check_iff,Body,and_assoc]
  constructor
  · rintro ⟨⟨_,_,inner,⟨f,mem,eq,acc,_⟩,tag,mpt⟩,rest⟩
    exact ⟨inner,⟨f,mem,eq,acc⟩,tag,mpt,rest⟩
  rintro ⟨inner,⟨f,mem,eq,acc⟩,tag,mpt,rest⟩
  exact ⟨⟨_,by simp [ObjectOrder.Ordered],inner,⟨f,mem,eq,acc,rfl⟩,tag,mpt⟩,rest⟩

theorem local_iff : localChecks d k xs = true ↔ Valid d k xs := by
  rw [localChecks,Bool.and_eq_true,Valid]
  constructor
  · rintro ⟨pass,all⟩
    obtain ⟨_,ok⟩ := decoded pass
    obtain ⟨count,signers,inners⟩ := (Batch.check_iff ok).mp all
    refine ⟨base_iff.mp pass,count,signers,?_⟩
    intro n mem
    obtain ⟨t,_,ne,good⟩ := inners n mem
    exact ⟨t,ne,base_iff.mp good⟩
  rintro ⟨body,count,signers,inners⟩
  have pass := base_iff.mpr body
  obtain ⟨_,ok⟩ := decoded pass
  refine ⟨pass,(Batch.check_iff ok).mpr ⟨count,signers,?_⟩⟩
  intro n mem
  obtain ⟨t,ne,good⟩ := inners n mem
  exact ⟨t,good.2.2.1,ne,base_iff.mpr good⟩

theorem read_iff : read d size xs = some k ↔
    32 ≤ size ∧ size ≤ 918744 ∧ Valid d k xs := by
  constructor
  · intro hit
    unfold read at hit
    split at hit
    · contradiction
    rename_i ok
    simp at ok
    cases tag : MptCheck.typeIn (xs.map top) with
    | none => simp [tag] at hit
    | some t =>
      simp [tag] at hit
      obtain ⟨yes,rfl⟩ := hit
      exact ⟨ok.1,ok.2,local_iff.mp yes⟩
  rintro ⟨lo,hi,good⟩
  simp [read,Nat.not_lt.mpr lo,Nat.not_lt.mpr hi,good.1.2.2.1,local_iff.mpr good]

theorem no_pseudo (ok : localChecks d k xs = true) : k ∉ [100,101,102] :=
  (local_iff.mp ok).1.2.2.2.2.2.2.1

theorem registered (ok : localChecks d k xs = true) : k ∈ Catalog.transactions := by
  obtain ⟨f,mem,eq,_⟩ := (local_iff.mp ok).1.2.1
  rw [← Registry.indices.1]
  exact List.mem_map.mpr ⟨_,mem,eq⟩

theorem accepted_fee (ok : localChecks d k xs = true) :
    ∃ fee, rows (xs.map top) 393224 = [fee] ∧ d.mpt fee = false := by
  obtain ⟨_,checked⟩ := decoded (Bool.and_eq_true_iff.mp ok).1
  exact Decoded.fee checked

theorem no_deeper (ok : localChecks d k xs = true)
    {n : Node} (mem : n ∈ Batch.contents Batch.raw xs) :
    k = Batch.batch ∧ (∃ f cs, n = .object f cs ∧ f.code = Batch.item) ∧
    Batch.contents Batch.raw (children n) = [] ∧
    ∃ t, t ≠ Batch.batch ∧ localChecks d t (children n) = true := by
  obtain ⟨_,checked⟩ := decoded (Bool.and_eq_true_iff.mp ok).1
  have kind : k = Batch.batch := by
    apply Classical.byContradiction
    intro ne
    rw [(Batch.shallow checked ne).1] at mem
    contradiction
  obtain ⟨t,ne,body⟩ := (local_iff.mp ok).2.2.2 n mem
  have good := base_iff.mpr body
  obtain ⟨_,inner⟩ := decoded good
  exact ⟨kind,Batch.raw_elements checked mem,(Batch.shallow inner ne).1,
    t,ne,by simp [localChecks,good,Batch.check,ne]⟩

end XRPL.LocalChecks
