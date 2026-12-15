import Decoded

/-! Decoded Batch shape and call structure, including both count checks.
    The body validator is a parameter and the local check is applied once
    per inner since construction excludes recursive batches. -/
namespace XRPL.Batch
open Template Nested

def raw := 983070
def signers := 983071
def batch := 71
def item := 917538

def select (code : Nat) (xs : List Node) :=
  xs.filter (fun n => (top n).code == code)

def contents (code : Nat) (xs : List Node) :=
  (select code xs).flatMap children

def nonBatch (valid : Nat → List Node → Bool) (n : Node) : Bool :=
  match MptCheck.typeIn ((children n).map top) with
  | none => false
  | some k => k != batch && valid k (children n)

def check (valid : Nat → List Node → Bool) (k : Nat) (xs : List Node) : Bool :=
  if k == batch then
    !(select raw xs).isEmpty &&
    decide ((contents raw xs).length ≤ 8) &&
    decide ((contents signers xs).length ≤ 24) &&
    (contents raw xs).all (nonBatch valid)
  else true

variable {code k : Nat} {xs : List Node} {n : Node} {strict : Bool}
  {mpt : Field → Bool} {out : List Slot} {valid : Nat → List Node → Bool}

theorem selected : n ∈ select code xs ↔ n ∈ xs ∧ (top n).code = code := by
  simp [select]

theorem map_select (code : Nat) (xs : List Node) :
    (select code xs).map top = rows (xs.map top) code := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [select,rows] at *
    simp only [List.filter_cons,List.map_cons]
    split <;> simp [ih]

theorem one_array (ok : Decoded.check strict k xs mpt = some out)
    (which : code = raw ∨ code = signers) : (select code xs).length ≤ 1 := by
  obtain ⟨_,_,_,_,_,bound⟩ := FormatCheck.required_once (Decoded.steps.mp ok).1.2
  rw [← List.length_map (f := top),map_select]
  apply bound
  rcases which with rfl|rfl <;> decide

set_option maxHeartbeats 3000000 in
theorem registry (f : Registry.Format) (mem : f ∈ Registry.transactions) :
    (raw ∈ f.fields.map Spec.code ↔ f.kind = batch) ∧
    (signers ∈ f.fields.map Spec.code ↔ f.kind = batch) ∧
    (f.kind = batch → ∃ s ∈ f.fields, s.code = raw ∧ s.style = .required) := by
  have all : Registry.transactions.all (fun row =>
      ((row.fields.map Spec.code).contains raw == (row.kind == batch)) &&
      ((row.fields.map Spec.code).contains signers == (row.kind == batch)) &&
      (row.kind != batch || row.fields.any (fun s => decide (s.code = raw ∧ s.style = .required)))) = true := by decide
  have got := List.all_eq_true.mp all _ mem
  by_cases eq : f.kind = batch
  · simp [eq] at got ⊢
    exact ⟨got.1.1,got.1.2,got.2⟩
  have ne : (f.kind == batch) = false := by simp [eq]
  simp [ne,eq] at got ⊢
  exact got

theorem raw_once (ok : Decoded.check strict batch xs mpt = some out) :
    ∃ a, select raw xs = [a] := by
  obtain ⟨f,mem,eq,once,_⟩ := FormatCheck.required_once (Decoded.steps.mp ok).1.2
  obtain ⟨s,hs,code,req⟩ := (registry f mem).2.2 eq
  have one := once _ hs req
  rw [code] at one
  apply List.length_eq_one_iff.mp
  rw [← List.length_map (f := top),map_select]
  exact one

theorem no_batch_fields (ok : Decoded.check strict k xs mpt = some out) (other : k ≠ batch)
    (which : code = raw ∨ code = signers) : select code xs = [] := by
  have accepted := (Decoded.steps.mp ok).1.2
  obtain ⟨f,mem,eq,_⟩ := FormatCheck.accepts_iff.mp accepted
  subst k
  have absent : code ∉ f.fields.map Spec.code := by
    rcases which with rfl|rfl
    · exact mt (registry f mem).1.mp other
    exact mt (registry f mem).2.1.mp other
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hx,c⟩ := selected.mp hx
  have b := Decoded.binary ok _ (List.mem_map_of_mem hx)
  have keep : discardable (top x).code = false := by simp [discardable]; omega
  have field := ((FormatCheck.exact_rules mem).mp ⟨out,accepted⟩).2 _ (List.mem_map_of_mem hx) keep
  exact absent (c ▸ field)

theorem raw_elements (ok : Decoded.check strict k xs mpt = some out)
    (mem : n ∈ contents raw xs) :
    ∃ f body, n = .object f body ∧ f.code = item := by
  obtain ⟨parent,hp,hc⟩ := List.mem_flatMap.mp mem
  obtain ⟨member,eq⟩ := selected.mp hp
  have well := ((inspect_iff _).mp ((Decoded.steps.mp ok).2.1 parent member)).2 parent .here
  cases parent with
  | scalar => contradiction
  | object f cs =>
    have hy : raw ∈ InnerTable.objects := eq ▸ well.1
    exact (show raw ∉ InnerTable.objects by decide) hy |>.elim
  | array f cs =>
    obtain ⟨entry,body,shape,tag⟩ := well.2 n hc
    change f.code = raw at eq
    exact ⟨entry,body,shape,tag item (by rw [eq]; decide)⟩

theorem nonBatch_iff : nonBatch valid n = true ↔
    ∃ t, MptCheck.typeIn ((children n).map top) = some t ∧ t ≠ batch ∧
      valid t (children n) = true := by
  unfold nonBatch
  cases MptCheck.typeIn ((children n).map top) <;> simp

theorem check_iff (ok : Decoded.check strict k xs mpt = some out) :
    check valid k xs = true ↔
      (contents raw xs).length ≤ 8 ∧ (contents signers xs).length ≤ 24 ∧
      ∀ x ∈ contents raw xs, ∃ t, MptCheck.typeIn ((children x).map top) = some t ∧
        t ≠ batch ∧ valid t (children x) = true := by
  by_cases eq : k = batch
  · subst k
    obtain ⟨a,one⟩ := raw_once ok
    simp [check,one,List.all_eq_true,nonBatch_iff,and_assoc]
  have a := no_batch_fields ok eq (Or.inl rfl)
  have b := no_batch_fields ok eq (Or.inr rfl)
  simp [check,eq,contents,a,b]

theorem shallow (ok : Decoded.check strict k xs mpt = some out)
    (other : k ≠ batch) : contents raw xs = [] ∧ contents signers xs = [] := by
  simp [contents,no_batch_fields ok other (Or.inl rfl),no_batch_fields ok other (Or.inr rfl)]

end XRPL.Batch
