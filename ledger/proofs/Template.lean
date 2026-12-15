import Std

/-! Field presence, omission and ordering for the release STObject::applyTemplate
    on an already decoded list. The declarative contract uses per-code lists.
    See Template.md for the release mapping and exclusions. -/
namespace XRPL.Template

inductive Style where
  | required
  | optional
  | defaulted
  deriving DecidableEq, BEq, Repr

structure Spec where
  code : Nat
  style : Style
  deriving DecidableEq, BEq, Repr

/-- Value is an opaque identity for the complete decoded field.
    The default predicate is supplied by the field's own type. -/
structure Field where
  code : Nat
  isDefault : Bool
  value : Nat
  deriving DecidableEq, BEq, Repr

structure Slot where
  code : Nat
  field : Option Field
  deriving DecidableEq, BEq, Repr

inductive Failure where
  | missing (code : Nat)
  | explicitDefault (code : Nat)
  | disallowed (code : Nat)
  deriving DecidableEq, BEq, Repr

def discardable (k : Nat) : Bool := decide (k % 65536 > 256)

/-- Search from the front. Return the first match and the list after erasure. -/
def pull (k : Nat) : List Field → Option Field × List Field
  | [] => (none,[])
  | f::fs =>
    if f.code = k then (some f,fs)
    else
      let p := pull k fs
      (p.1,f::p.2)

def fault (s : Spec) : Option Field → Option Failure
  | none => if s.style = .required then some (.missing s.code) else none
  | some f => if s.style = .defaulted && f.isDefault then
      some (.explicitDefault s.code) else none

def extra : List Field → Option Failure
  | [] => none
  | f::fs => if discardable f.code then extra fs else some (.disallowed f.code)

def addSlot (x : Slot) : Except Failure (List Slot) → Except Failure (List Slot)
  | .error e => .error e
  | .ok xs => .ok (x::xs)

def finish (xs : List Field) : Except Failure (List Slot) :=
  match extra xs with
  | none => .ok []
  | some e => .error e

def applyTemplate : List Spec → List Field → Except Failure (List Slot)
  | [], xs => finish xs
  | s::ss, xs =>
    let p := pull s.code xs
    match fault s p.1 with
    | some e => .error e
    | none => addSlot ⟨s.code,p.1⟩ (applyTemplate ss p.2)

/-- Declarative view of all original fields with a given code. -/
def rows (xs : List Field) (k : Nat) : List Field := xs.filter (fun f => f.code == k)

def Allowed (s : Spec) (v : Option Field) : Prop :=
  (s.style = .required → v ≠ none) ∧
  (s.style = .defaulted → ∀ f, v = some f → f.isDefault = false)

def Accepts (schema : List Spec) (xs : List Field) : Prop :=
  (∀ s ∈ schema, Allowed s (rows xs s.code).head?) ∧
  (∀ k, discardable k = false →
    (rows xs k).length ≤ if k ∈ schema.map Spec.code then 1 else 0)

def layout (schema : List Spec) (xs : List Field) : List Slot :=
  schema.map (fun s => ⟨s.code,(rows xs s.code).head?⟩)

/-- Independent search for the first template violation on the original input. -/
def firstFault : List Spec → List Field → Option Failure
  | [], _ => none
  | s::ss, xs =>
    match fault s (rows xs s.code).head? with
    | some e => some e
    | none => firstFault ss xs

def residue : List Spec → List Field → List Field
  | [], xs => xs
  | s::ss, xs => residue ss (pull s.code xs).2

def verdict (schema : List Spec) (xs : List Field) : Option Failure :=
  match firstFault schema xs with
  | some e => some e
  | none => extra (residue schema xs)

def result (e : Option Failure) (out : List Slot) : Except Failure (List Slot) :=
  match e with
  | some err => .error err
  | none => .ok out

theorem discardable_packed (t i : Nat) (hi : i < 65536) :
    discardable (65536 * t + i) = decide (i > 256) := by
  simp [discardable, Nat.add_mod, Nat.mod_eq_of_lt hi]

theorem rows_cons (f : Field) (fs : List Field) (k : Nat) :
    rows (f::fs) k = if f.code = k then f::rows fs k else rows fs k := by
  simp [rows,List.filter_cons]

theorem pull_value (k : Nat) (xs : List Field) :
    (pull k xs).1 = (rows xs k).head? := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    by_cases e : f.code = k <;> simp [pull,e,rows_cons,ih]

theorem pull_tail (k : Nat) (xs : List Field) :
    rows (pull k xs).2 k = (rows xs k).tail := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    by_cases e : f.code = k <;> simp [pull,e,rows_cons,ih]

theorem pull_other {j k : Nat} (h : j ≠ k) (xs : List Field) :
    rows (pull k xs).2 j = rows xs j := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    by_cases e : f.code = k <;> simp [pull,e,rows_cons,ih,Ne.symm h]

theorem pull_sublist (k : Nat) (xs : List Field) :
    (pull k xs).2.Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons f fs ih =>
    by_cases e : f.code = k
    · simp only [pull,e,if_true]
      exact .cons f (List.Sublist.refl _)
    · simp only [pull,e,if_false]
      exact .cons₂ f ih

theorem pull_perm (k : Nat) (xs : List Field) :
    ((pull k xs).1.toList ++ (pull k xs).2).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons f fs ih =>
    by_cases e : f.code = k
    · simp [pull,e]
    · simp only [pull,e,if_false]
      cases h : (pull k fs).1 with
      | none =>
        rw [h] at ih
        exact .cons f ih
      | some a =>
        rw [h] at ih
        exact (List.Perm.swap f a _).trans (.cons f ih)

theorem residue_rows {schema : List Spec} (u : (schema.map Spec.code).Nodup)
    (xs : List Field) (k : Nat) :
    rows (residue schema xs) k =
      if k ∈ schema.map Spec.code then (rows xs k).tail else rows xs k := by
  induction schema generalizing xs with
  | nil => simp [residue]
  | cons s ss ih =>
    simp only [List.map_cons,List.nodup_cons] at u
    rw [residue,ih u.2]
    by_cases h : k = s.code
    · simp [h,u.1,pull_tail]
    · simp [h,pull_other h]

theorem residue_sublist (schema : List Spec) (xs : List Field) :
    (residue schema xs).Sublist xs := by
  induction schema generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons s ss ih => exact (ih _).trans (pull_sublist _ _)

theorem extra_iff (xs : List Field) :
    extra xs = none ↔ ∀ k, discardable k = false → (rows xs k).length = 0 := by
  induction xs with
  | nil => simp [extra,rows]
  | cons f fs ih =>
    cases hd : discardable f.code with
    | false =>
      constructor
      · simp [extra,hd]
      · intro hall
        specialize hall f.code hd
        simp [rows_cons] at hall
    | true =>
      simp only [extra,hd,if_true,ih]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      have ne : f.code ≠ k := fun e => by simp [e,hk] at hd
      simp [rows_cons,ne]

theorem residue_ok {schema : List Spec} (u : (schema.map Spec.code).Nodup)
    (xs : List Field) :
    extra (residue schema xs) = none ↔
      ∀ k, discardable k = false →
        (rows xs k).length ≤ if k ∈ schema.map Spec.code then 1 else 0 := by
  rw [extra_iff]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [residue_rows u]
  by_cases h : k ∈ schema.map Spec.code
  · simp only [h,if_true,List.length_tail]
    omega
  · simp [h]

/-- A separate input-order scan. Spend one remaining code token per encounter. -/
def firstExtra (codes : List Nat) : List Field → Option Failure
  | [] => none
  | f::fs =>
    if f.code ∈ codes then firstExtra (codes.erase f.code) fs
    else if discardable f.code then firstExtra codes fs
    else some (.disallowed f.code)

theorem firstExtra_pull (k : Nat) (codes : List Nat) (xs : List Field) :
    firstExtra (k::codes) xs = firstExtra codes (pull k xs).2 := by
  induction xs generalizing codes with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : f.code = k
    · simp [firstExtra,pull,h]
    · by_cases mem : f.code ∈ codes
      · simp [firstExtra,pull,h,mem,List.erase_cons,Ne.symm h,ih]
      · simp [firstExtra,pull,h,mem,ih]

theorem firstExtra_eq (schema : List Spec) (xs : List Field) :
    firstExtra (schema.map Spec.code) xs = extra (residue schema xs) := by
  induction schema generalizing xs with
  | nil =>
    induction xs with
    | nil => rfl
    | cons f fs ih =>
      simp only [List.map_nil,residue] at ih
      simp [firstExtra,residue,extra,ih]
  | cons s ss ih => rw [List.map_cons,firstExtra_pull,residue,ih]

theorem fault_none (s : Spec) (v : Option Field) :
    fault s v = none ↔ Allowed s v := by
  obtain ⟨k,sty⟩ := s
  cases v with
  | none => cases sty <;> simp [fault,Allowed]
  | some f =>
    obtain ⟨c,d,z⟩ := f
    cases sty <;> cases d <;> simp [fault,Allowed]

theorem firstFault_ok (schema : List Spec) (xs : List Field) :
    firstFault schema xs = none ↔
      ∀ s ∈ schema, Allowed s (rows xs s.code).head? := by
  induction schema with
  | nil => simp [firstFault]
  | cons s ss ih =>
    rw [List.forall_mem_cons,← fault_none,← ih,firstFault]
    cases fault s (rows xs s.code).head? <;> simp

theorem firstFault_congr {schema : List Spec} {xs ys : List Field}
    (h : ∀ s ∈ schema, rows xs s.code = rows ys s.code) :
    firstFault schema xs = firstFault schema ys := by
  induction schema with
  | nil => rfl
  | cons s ss ih =>
    rw [List.forall_mem_cons] at h
    rw [firstFault,firstFault,h.1,ih h.2]

theorem layout_congr {schema : List Spec} {xs ys : List Field}
    (h : ∀ s ∈ schema, rows xs s.code = rows ys s.code) :
    layout schema xs = layout schema ys := by
  apply List.map_congr_left
  intro s hs
  rw [h s hs]

theorem rows_fresh {schema : List Spec} {k : Nat} (h : k ∉ schema.map Spec.code)
    (xs : List Field) : ∀ s ∈ schema, rows (pull k xs).2 s.code = rows xs s.code := by
  intro s hs
  apply pull_other
  exact fun e => h (List.mem_map.mpr ⟨s,hs,e⟩)

theorem exact_run {schema : List Spec} (unique : (schema.map Spec.code).Nodup)
    (xs : List Field) :
    applyTemplate schema xs = result (verdict schema xs) (layout schema xs) := by
  induction schema generalizing xs with
  | nil =>
    simp only [applyTemplate, finish, verdict, firstFault, residue, layout, List.map_nil]
    cases extra xs <;> rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    have agree := rows_fresh unique.1 xs
    have hs : layout (s::ss) xs = ⟨s.code,(rows xs s.code).head?⟩ :: layout ss xs := rfl
    simp only [applyTemplate, pull_value, ih unique.2, layout_congr agree, hs,
      verdict, firstFault, firstFault_congr agree, residue]
    cases fault s (rows xs s.code).head? with
    | some e => rfl
    | none =>
      cases firstFault ss xs with
      | some e => rfl
      | none =>
        cases extra (residue ss (pull s.code xs).2) <;> rfl

theorem verdict_none {schema : List Spec} (unique : (schema.map Spec.code).Nodup)
    (xs : List Field) :
    verdict schema xs = none ↔ Accepts schema xs := by
  rw [Accepts,← firstFault_ok,← residue_ok unique,verdict]
  cases firstFault schema xs <;> simp

theorem ok_iff {schema : List Spec} {xs : List Field} {out : List Slot}
    (unique : (schema.map Spec.code).Nodup) :
    applyTemplate schema xs = .ok out ↔ Accepts schema xs ∧ out = layout schema xs := by
  rw [exact_run unique,← verdict_none unique]
  cases verdict schema xs <;> simp [result,eq_comm]

theorem success_iff {schema : List Spec} {xs : List Field}
    (unique : (schema.map Spec.code).Nodup) :
    (∃ out, applyTemplate schema xs = .ok out) ↔ Accepts schema xs := by
  simp [ok_iff unique]

theorem failure_iff {schema : List Spec} {xs : List Field} {e : Failure}
    (unique : (schema.map Spec.code).Nodup) :
    applyTemplate schema xs = .error e ↔ verdict schema xs = some e := by
  rw [exact_run unique]
  cases verdict schema xs <;> simp [result]

/-- An error arises from the first specification fault. Only when there is
    no such fault, the input-order scan chooses the first uncovered field. -/
theorem first_error {schema : List Spec} {xs : List Field} {e : Failure}
    (unique : (schema.map Spec.code).Nodup) :
    applyTemplate schema xs = .error e ↔
      firstFault schema xs = some e ∨
        (firstFault schema xs = none ∧ firstExtra (schema.map Spec.code) xs = some e) := by
  rw [failure_iff unique,verdict,firstExtra_eq]
  cases firstFault schema xs <;> simp

theorem output_codes {schema : List Spec} {xs : List Field} {out : List Slot}
    (unique : (schema.map Spec.code).Nodup)
    (ok : applyTemplate schema xs = .ok out) :
    out.map Slot.code = schema.map Spec.code := by
  rw [((ok_iff unique).mp ok).2]
  simp [layout,List.map_map,Function.comp_def]

theorem layout_perm {schema : List Spec} (unique : (schema.map Spec.code).Nodup)
    (xs : List Field) :
    ((layout schema xs).filterMap Slot.field ++ residue schema xs).Perm xs := by
  induction schema generalizing xs with
  | nil => exact .refl _
  | cons s ss ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    have h := (ih unique.2 (pull s.code xs).2).append_left (pull s.code xs).1.toList
    have step := h.trans (pull_perm s.code xs)
    rw [layout_congr (rows_fresh unique.1 xs),pull_value] at step
    simp only [residue,layout,List.map_cons,List.filterMap_cons] at step ⊢
    cases ef : (rows xs s.code).head? <;> rw [ef] at step <;> exact step

theorem all_discardable (xs : List Field) :
    extra xs = none ↔ ∀ f ∈ xs, discardable f.code = true := by
  induction xs with
  | nil => simp [extra]
  | cons f fs ih =>
    cases h : discardable f.code <;> simp [extra,h,List.forall_mem_cons,ih]

/-- No field identity can be lost except a discardable, or manufactured. -/
theorem preservation {schema : List Spec} {xs : List Field} {out : List Slot}
    (unique : (schema.map Spec.code).Nodup)
    (ok : applyTemplate schema xs = .ok out) :
    ∃ discarded : List Field, discarded.Sublist xs ∧
      (∀ f ∈ discarded, discardable f.code = true) ∧
      (out.filterMap Slot.field ++ discarded).Perm xs := by
  obtain ⟨good,h⟩ := (ok_iff unique).mp ok
  refine ⟨residue schema xs,residue_sublist _ _,?_,?_⟩
  · exact (all_discardable _).mp ((residue_ok unique _).mpr good.2)
  · rw [h]
    exact layout_perm unique _

theorem binary_preservation {schema : List Spec} {xs : List Field} {out : List Slot}
    (unique : (schema.map Spec.code).Nodup)
    (ok : applyTemplate schema xs = .ok out)
    (binary : ∀ f ∈ xs, f.code % 65536 < 256) :
    (out.filterMap Slot.field).Perm xs := by
  obtain ⟨ds,hsub,hdiscard,hperm⟩ := preservation unique ok
  cases ds with
  | nil => simpa using hperm
  | cons f fs =>
    have h := binary f (hsub.subset List.mem_cons_self)
    have hd := hdiscard f List.mem_cons_self
    simp [discardable] at hd
    omega

theorem duplicate_rejected {schema : List Spec} {xs : List Field} {k : Nat}
    (unique : (schema.map Spec.code).Nodup)
    (kept : discardable k = false) (duplicate : 2 ≤ (rows xs k).length) :
    ∃ e, applyTemplate schema xs = .error e := by
  cases h : applyTemplate schema xs with
  | error e => exact ⟨e,rfl⟩
  | ok out =>
    have b := ((ok_iff unique).mp h).1.2 k kept
    split at b <;> omega

theorem perm_short {xs ys : List Field} (p : xs.Perm ys) (h : xs.length ≤ 1) :
    xs = ys := by
  cases xs with
  | nil => exact p.symm.eq_nil.symm
  | cons f fs =>
    cases fs with
    | nil => exact p.symm.eq_singleton.symm
    | cons => simp at h

/-- Permutations of the input preserve successful output if no schema field
    has an ambiguous first occurrence. It suffices that the schema codes
    are all non-discardable, as is the case for ordinary binary fields. -/
theorem permutation {schema : List Spec} {xs ys : List Field} {out : List Slot}
    (unique : (schema.map Spec.code).Nodup)
    (kept : ∀ s ∈ schema, discardable s.code = false)
    (ok : applyTemplate schema xs = .ok out)
    (p : xs.Perm ys) : applyTemplate schema ys = .ok out := by
  obtain ⟨good,h⟩ := (ok_iff unique).mp ok
  have rp (k : Nat) : (rows xs k).Perm (rows ys k) := p.filter _
  have agree : ∀ s ∈ schema, rows xs s.code = rows ys s.code := by
    intro s hs
    apply perm_short (rp _)
    have mem : s.code ∈ schema.map Spec.code := List.mem_map.mpr ⟨s,hs,rfl⟩
    simpa [mem] using good.2 s.code (kept s hs)
  apply (ok_iff unique).mpr
  refine ⟨⟨?_,?_⟩,h.trans (layout_congr agree)⟩
  · intro s hs
    rw [← agree s hs]
    exact good.1 s hs
  · intro k hk
    rw [← (rp k).length_eq]
    exact good.2 k hk

/-- Cardinality-based rule specialized to non-discardable template codes. -/
def Shape (style : Style) (entries : List Field) : Prop :=
  match style with
  | .required => entries.length = 1
  | .optional => entries.length ≤ 1
  | .defaulted => entries = [] ∨ ∃ f, entries = [f] ∧ f.isDefault = false

theorem shape_iff (s : Spec) (entries : List Field) :
    Shape s.style entries ↔ Allowed s entries.head? ∧ entries.length ≤ 1 := by
  obtain ⟨k,sty⟩ := s
  cases entries with
  | nil => cases sty <;> simp [Shape,Allowed]
  | cons f fs =>
    cases fs with
    | nil => cases sty <;> simp [Shape,Allowed]
    | cons => cases sty <;> simp [Shape]

theorem field_rules {schema : List Spec} {xs : List Field}
    (unique : (schema.map Spec.code).Nodup)
    (kept : ∀ s ∈ schema, discardable s.code = false) :
    (∃ out, applyTemplate schema xs = .ok out) ↔
      (∀ s ∈ schema, Shape s.style (rows xs s.code)) ∧
      (∀ f ∈ xs, discardable f.code = false → f.code ∈ schema.map Spec.code) := by
  rw [success_iff unique]
  constructor
  · intro good
    constructor
    · intro s hs
      have mem : s.code ∈ schema.map Spec.code := List.mem_map.mpr ⟨s,hs,rfl⟩
      apply (shape_iff s _).mpr
      refine ⟨good.1 s hs,?_⟩
      simpa [mem] using good.2 s.code (kept s hs)
    · intro f hf kept'
      apply Decidable.byContradiction
      intro bad
      have absent := good.2 f.code kept'
      simp [bad] at absent
      have member : f ∈ rows xs f.code := List.mem_filter.mpr ⟨hf,by simp⟩
      simp [absent] at member
  · rintro ⟨shapes,covered⟩
    constructor
    · exact fun s hs => ((shape_iff s _).mp (shapes s hs)).1
    · intro k hk
      split
      next mem =>
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
        exact ((shape_iff s _).mp (shapes s hs)).2
      next miss =>
        have absent : rows xs k = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro f hf e
          have he := beq_iff_eq.mp e
          subst k
          exact miss (covered f hf hk)
        simp [absent]

theorem reapply_present {schema : List Spec} {xs : List Field} {out : List Slot}
    (unique : (schema.map Spec.code).Nodup)
    (kept : ∀ s ∈ schema, discardable s.code = false)
    (ok : applyTemplate schema xs = .ok out)
    (binary : ∀ f ∈ xs, f.code % 65536 < 256) :
    applyTemplate schema (out.filterMap Slot.field) = .ok out :=
  permutation unique kept ok (binary_preservation unique ok binary).symm

/-- Link the bit-level definition to the arithmetic code when the index fits. -/
theorem packed_code (t i : Nat) (hi : i < 65536) :
    (t <<< 16 ||| i) = 65536 * t + i := by
  have hi' : i < 2^16 := hi
  have low : (t <<< 16 ||| i) % 65536 = i := by
    change _ % 2^16 = i
    rw [Nat.or_mod_two_pow]
    simp [Nat.shiftLeft_eq,Nat.mod_eq_of_lt hi']
  have high : (t <<< 16 ||| i) / 65536 = t := by
    change _ / 2^16 = t
    rw [Nat.or_div_two_pow]
    simp [Nat.shiftLeft_eq,Nat.div_eq_of_lt hi']
  omega

#print axioms packed_code
#print axioms reapply_present
#print axioms exact_run
#print axioms ok_iff
#print axioms success_iff
#print axioms first_error
#print axioms preservation
#print axioms binary_preservation
#print axioms duplicate_rejected
#print axioms permutation
#print axioms field_rules

end XRPL.Template
