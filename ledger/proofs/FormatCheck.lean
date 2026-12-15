import Registry

/-! Exact top-level field presence for every extracted release template.
    Input values are decoded by the caller, including the default predicate. -/
namespace XRPL.FormatCheck
open Template Registry

def table (tx : Bool) := if tx then transactions else ledger_entries

def codes (tx : Bool) := if tx then Catalog.transactions else Catalog.entries

def select (tx : Bool) (kind : Nat) : Option Format :=
  (table tx).find? (fun f => f.kind == kind)

def check (tx : Bool) (kind : Nat) (xs : List Field) : Option (Except Failure (List Slot)) :=
  (fun f => applyTemplate f.fields xs) <$> select tx kind

variable {f g : Format} {tx : Bool} {kind : Nat} {xs : List Field} {out : List Slot} {err : Failure}

theorem table_keys (tx : Bool) : (table tx).map Format.kind = codes tx ∧
    ((table tx).map Format.kind).Nodup := by
  cases tx with
  | true =>
    exact ⟨indices.1,by rw [table,if_pos rfl,indices.1]; exact Catalog.transactions_unique⟩
  | false =>
    exact ⟨indices.2,by simp only [table,Bool.false_eq_true,if_false,indices.2]; exact Catalog.entries_unique⟩

theorem includes (mem : f ∈ table tx) : f ∈ allFormats := by
  unfold table at mem
  unfold allFormats
  split at mem
  · exact List.mem_append_left _ mem
  exact List.mem_append_right _ mem

theorem kind_unique {fs : List Format} (unique : (fs.map Format.kind).Nodup)
    (x : f ∈ fs) (y : g ∈ fs) (eq : f.kind = g.kind) : f = g := by
  induction fs with
  | nil => contradiction
  | cons h rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp x with rfl|left <;> rcases List.mem_cons.mp y with rfl|right
    · rfl
    · exact (fresh (List.mem_map.mpr ⟨_,right,eq.symm⟩)).elim
    · exact (fresh (List.mem_map.mpr ⟨_,left,eq⟩)).elim
    exact ih tail left right

theorem select_iff : select tx kind = some f ↔ f ∈ table tx ∧ f.kind = kind := by
  have found {g : Format} (eq : select tx kind = some g) : g ∈ table tx ∧ g.kind = kind :=
    by
      unfold select at eq
      have got := List.find?_some eq
      exact ⟨List.mem_of_find?_eq_some eq,eq_of_beq got⟩
  refine ⟨found,?_⟩
  rintro ⟨mem,rfl⟩
  cases hit : select tx f.kind with
  | none =>
    have bad := List.find?_eq_none.mp hit f mem
    simp at bad
  | some g =>
    have got := found hit
    exact congrArg some (kind_unique (table_keys tx).2 got.1 mem got.2)

theorem unknown_iff : check tx kind xs = none ↔ kind ∉ codes tx := by
  rw [← (table_keys tx).1]
  simp [check,select,List.find?_eq_none]

theorem accepts_iff : check tx kind xs = some (.ok out) ↔
    ∃ f ∈ table tx, f.kind = kind ∧ Accepts f.fields xs ∧ out = layout f.fields xs := by
  rw [check,Option.map_eq_some]
  constructor
  · rintro ⟨f,s,ok⟩
    obtain ⟨mem,same⟩ := select_iff.mp s
    exact ⟨f,mem,same,(ok_iff (checked (includes mem)).1).mp ok⟩
  rintro ⟨f,mem,same,h⟩
  exact ⟨f,select_iff.mpr ⟨mem,same⟩,(ok_iff (checked (includes mem)).1).mpr h⟩

theorem failure : check tx kind xs = some (.error err) ↔
    ∃ f ∈ table tx, f.kind = kind ∧ verdict f.fields xs = some err := by
  rw [check,Option.map_eq_some]
  constructor
  · rintro ⟨f,s,ok⟩
    obtain ⟨mem,same⟩ := select_iff.mp s
    exact ⟨f,mem,same,(failure_iff (checked (includes mem)).1).mp ok⟩
  rintro ⟨f,mem,same,h⟩
  exact ⟨f,select_iff.mpr ⟨mem,same⟩,(failure_iff (checked (includes mem)).1).mpr h⟩

theorem required_once (ok : check tx kind xs = some (.ok out)) :
    ∃ f ∈ table tx, f.kind = kind ∧
      (∀ s ∈ f.fields, s.style = .required → (rows xs s.code).length = 1) ∧
      (rows xs (tag f)).length = 1 ∧
      ∀ k, discardable k = false → (rows xs k).length ≤ 1 := by
  obtain ⟨f,mem,eq,acc,_⟩ := accepts_iff.mp ok
  obtain ⟨_,each,s,ins,tagEq,req⟩ := checked (includes mem)
  have bound (k) (h : discardable k = false) : (rows xs k).length ≤ 1 := by
    have b := acc.2 k h
    split at b <;> omega
  have one (r : Spec) (hr : r ∈ f.fields) (must : r.style = .required) :
      (rows xs r.code).length = 1 := by
    have nonempty := (acc.1 r hr).1 must
    have high := bound r.code (each r hr).2
    cases hs : rows xs r.code with
    | nil => simp [hs] at nonempty
    | cons y ys => simp [hs] at high; simp [high]
  exact ⟨f,mem,eq,one,tagEq ▸ one s ins req,bound⟩

theorem exact_rules (mem : f ∈ table tx) :
    (∃ slots, check tx f.kind xs = some (.ok slots)) ↔
    (∀ s ∈ f.fields, Shape s.style (rows xs s.code)) ∧
      (∀ x ∈ xs, discardable x.code = false → x.code ∈ f.fields.map Spec.code) := by
  have safe := checked (includes mem)
  have pick := select_iff.mpr ⟨mem,rfl⟩
  simp only [check,pick,Option.map_some,Option.some.injEq]
  exact field_rules safe.1 (fun _ hk => (safe.2.1 _ hk).2)

theorem permute {ys : List Field} (ok : check tx kind xs = some (.ok out))
    (perm : xs.Perm ys) : check tx kind ys = some (.ok out) := by
  obtain ⟨f,mem,eq,acc⟩ := accepts_iff.mp ok
  have safe := checked (includes mem)
  have yes := (ok_iff safe.1).mpr acc
  have other := permutation safe.1 (fun _ hk => (safe.2.1 _ hk).2) yes perm
  exact accepts_iff.mpr ⟨f,mem,eq,(ok_iff safe.1).mp other⟩

theorem retained (ok : check tx kind xs = some (.ok out))
    (binary : ∀ x ∈ xs, x.code % 65536 < 256) : (out.filterMap Slot.field).Perm xs := by
  obtain ⟨f,mem,_,acc⟩ := accepts_iff.mp ok
  have unique := (checked (includes mem)).1
  exact binary_preservation unique ((ok_iff unique).mpr acc) binary

end XRPL.FormatCheck
