import DelegateGrant

/-! Refine the unordered granular sandbox to a family-specific list of
    flag masks and field permissions, and project away common fields. -/
namespace XRPL.DelegateFields
open DelegateRegistry (Entry table target)
open DelegateSet (Row)
open DelegateUtils (values granular sandbox)
open CommonStages (Early)

structure Family where
  kind : Nat
  entries : List Entry
  exact : table.filter (fun p => p.kind == kind) = entries

def common := Registry.transactionsCommon.map Template.Spec.code

def held (f : Family) (old : Option Row) := ∃ p ∈ f.entries, p.value ∈ values old

def covers (f : Family) (old : Option Row) (code : Nat) :=
  code ∈ common ∨ ∃ p ∈ f.entries, p.value ∈ values old ∧ code ∈ p.fields

def mask (f : Family) (old : Option Row) :=
  (f.entries.filter (fun p => (values old).contains p.value)).foldr
    (fun (p : Entry) acc => p.flags ||| acc) 0

def flags (f : Family) (old : Option Row) (w : Nat) :=
  w &&& ((2^32-1) ^^^ mask f old) = 0

def need (present : Bool) (code : Nat) : List Nat := if present then [code] else []

def fields (f : Family) (old : Option Row) (codes : List Nat) :=
  ∀ c ∈ codes, covers f old c

variable {f : Family} {old : Option Row} {p : Entry} {v d w k : Nat}
  {specific base : List Nat} {semantic : Early}

theorem family_mem : p ∈ f.entries ↔ p ∈ table ∧ p.kind = f.kind := by
  simp [← f.exact]

theorem granular_mem : v ∈ granular old f.kind ↔
    ∃ p ∈ f.entries, p.value = v ∧ v ∈ values old := by
  rw [DelegateUtils.granular_iff,DelegateRegistry.target_iff]
  simp only [family_mem]
  constructor
  · rintro ⟨yes,p,mem,eq,tag⟩
    exact ⟨p,⟨mem,tag⟩,eq,yes⟩
  rintro ⟨p,⟨mem,tag⟩,eq,yes⟩
  exact ⟨yes,p,mem,eq,tag⟩

theorem held_iff : granular old f.kind ≠ [] ↔ held f old := by
  constructor
  · intro h
    obtain ⟨v,mem⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨p,inFamily,eq,inRow⟩ := granular_mem.mp mem
    exact ⟨p,inFamily,eq.symm ▸ inRow⟩
  rintro ⟨p,mem,yes⟩ h
  have hit : p.value ∈ granular old f.kind := granular_mem.mpr ⟨p,mem,rfl,yes⟩
  simp [h] at hit

theorem entry_facts (h : p ∈ f.entries) :
    DelegateUtils.allowedFlags p.value = p.flags ∧
    (DelegateUtils.permitted p.value k = true ↔ k ∈ p.fields ∨ k ∈ common) := by
  have found := DelegateRegistry.lookup_iff.mpr ⟨(family_mem.mp h).1,rfl⟩
  simp [DelegateUtils.allowedFlags,DelegateUtils.permitted,found,common]

theorem bits {xs : List Entry} {i : Nat} :
    (xs.foldr (fun (p : Entry) acc => p.flags ||| acc) 0).testBit i = true ↔
      ∃ p ∈ xs, p.flags.testBit i = true := by
  induction xs <;> simp [Nat.testBit_or, *]

theorem union_eq : DelegateUtils.unionFlags (granular old f.kind) = mask f old := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [DelegateUtils.union_iff,mask,bits]
  simp only [List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨v,h,b⟩
    obtain ⟨p,mem,rfl,inRow⟩ := granular_mem.mp h
    exact ⟨p,⟨mem,inRow⟩,by rwa [(entry_facts (k := 0) mem).1] at b⟩
  rintro ⟨p,⟨mem,inRow⟩,b⟩
  exact ⟨p.value,granular_mem.mpr ⟨p,mem,rfl,inRow⟩,by rwa [(entry_facts (k := 0) mem).1]⟩

theorem permitted_iff (any : held f old) :
    (∃ v ∈ granular old f.kind, DelegateUtils.permitted v k = true) ↔ covers f old k := by
  constructor
  · rintro ⟨v,h,b⟩
    obtain ⟨p,mem,rfl,inRow⟩ := granular_mem.mp h
    rcases (entry_facts mem).2.mp b with fld | shared
    · exact .inr ⟨p,mem,inRow,fld⟩
    exact .inl shared
  rintro (shared|⟨p,mem,inRow,fld⟩)
  · obtain ⟨p,mem,inRow⟩ := any
    exact ⟨p.value,granular_mem.mpr ⟨p,mem,rfl,inRow⟩,(entry_facts mem).2.mpr (.inr shared)⟩
  exact ⟨p.value,granular_mem.mpr ⟨p,mem,rfl,inRow⟩,(entry_facts mem).2.mpr (.inl fld)⟩

theorem sandbox_iff (any : held f old) :
    sandbox (granular old f.kind) w specific = true ↔ flags f old w ∧ fields f old specific := by
  simp only [sandbox,Bool.and_eq_true,beq_iff_eq,union_eq,flags,List.all_eq_true,
    List.any_eq_true,permitted_iff any,fields]

theorem check_iff :
    DelegateUtils.check (some d) old f.kind w specific semantic = .success ↔
    f.kind+1 ∈ values old ∨ (held f old ∧ flags f old w ∧ fields f old specific ∧
      semantic = .success) := by
  rw [DelegateUtils.check_iff,held_iff]
  by_cases any : held f old
  · simp [any,sandbox_iff any,and_assoc]
  simp [any]

theorem append_common (h : base ⊆ common) :
    DelegateUtils.check (some d) old f.kind w (base ++ specific) semantic = .success ↔
    DelegateUtils.check (some d) old f.kind w specific semantic = .success := by
  have field : fields f old (base ++ specific) ↔ fields f old specific := by
    constructor
    · exact fun ok c mem => ok c (List.mem_append_right base mem)
    intro ok c m
    rcases List.mem_append.mp m with i|j
    · exact .inl (h i)
    exact ok c j
  rw [check_iff,check_iff,field]

theorem mask_eq {word : Nat} (any : held f old) (same : ∀ p ∈ f.entries, p.flags = word) :
    mask f old = word := by
  have shape : ∀ items : List Entry, items ≠ [] → (∀ p ∈ items, p.flags = word) →
      items.foldr (fun (p : Entry) acc => p.flags ||| acc) 0 = word := by
    intro items
    induction items with
    | nil => simp
    | cons x xs ih =>
      intro _ all
      have eq := all x (by simp)
      by_cases h : xs = []
      · simp [h,eq]
      simp [eq,ih h (fun p mem => all _ (List.mem_cons_of_mem _ mem))]
  apply shape
  · obtain ⟨p,mem,row⟩ := any
    intro bad
    have yes : p ∈ f.entries.filter (fun a => (values old).contains a.value) := List.mem_filter.mpr ⟨mem,(List.contains_iff_mem.mpr row)⟩
    rw [bad] at yes
    cases yes
  intro p h
  exact same p (List.mem_filter.mp h).1

theorem allowed_single {code : Nat} : fields f old [code] ↔ covers f old code := by
  simp [fields]

theorem allowed_need {code : Nat} {b : Bool} :
    fields f old (need b code) ↔ (b = true → covers f old code) := by
  cases b <;> simp [fields,need]

theorem allowed_append : fields f old (base ++ specific) ↔
    fields f old base ∧ fields f old specific := by
  simp [fields,or_imp,forall_and]

theorem uniform {cs : List Nat} {k : Nat} (any : held f old)
    (same : ∀ p ∈ f.entries, p.fields = cs) :
    covers f old k ↔ k ∈ common ∨ k ∈ cs := by
  constructor
  · rintro (b|⟨p,mem,_,h⟩)
    · exact .inl b
    exact .inr (same p mem ▸ h)
  rintro (b|v)
  · exact .inl b
  obtain ⟨p,mem,yes⟩ := any
  exact .inr ⟨p,mem,yes,by rwa [same p mem]⟩

theorem need_ok {k : Nat} {b : Bool} (h : covers f old k) :
    fields f old (need b k) ↔ True := by simp [allowed_need,h]

theorem need_forbidden {k : Nat} {b : Bool} (h : ¬covers f old k) :
    fields f old (need b k) ↔ b = false := by simp [allowed_need,h]

theorem uniform_flags (any : held f old) (same : ∀ p ∈ f.entries, p.flags = 0xc0000000) :
    flags f old w ↔ w &&& 0x3fffffff = 0 := by
  rw [flags,mask_eq any same]
  rfl

theorem flags_iff (bounded : w < 2^32) : flags f old w ↔
    ∀ i, w.testBit i = true →
      ∃ p ∈ f.entries, p.value ∈ values old ∧ p.flags.testBit i = true := by
  simp only [flags,DelegateUtils.mask_iff bounded,mask,bits,List.mem_filter,
    List.contains_iff_mem,and_assoc]

theorem one_bit {i value : Nat} (bounded : w < 2^32) (pass : flags f old w)
    (onBit : w.testBit i = true)
    (single : ∀ p ∈ f.entries, p.flags.testBit i = true → p.value = value) :
    value ∈ values old := by
  obtain ⟨p,h,ok,yes⟩ := (flags_iff bounded).mp pass i onBit
  exact single p h yes ▸ ok

theorem ceiling {word : Nat} (bounded : w < 2^32) (pass : flags f old w)
    (ceiling : ∀ p ∈ f.entries, p.flags < 2^32 ∧ p.flags &&& ((2^32-1) ^^^ word) = 0) :
    w &&& ((2^32-1) ^^^ word) = 0 := by
  rw [DelegateUtils.mask_iff bounded]
  intro i hi
  obtain ⟨p,mem,_,yes⟩ := (flags_iff bounded).mp pass i hi
  obtain ⟨small,ok⟩ := ceiling p mem
  exact (DelegateUtils.mask_iff small).mp ok i yes

end XRPL.DelegateFields
