import DelegateAccount
import DelegatePayment
import DelegateTrust
import DelegateMPT

/-! Relate the present-field projection used by the four granular checks
    to successful template application on decoded transaction fields. -/
namespace XRPL.DelegateFormats
open DelegateFields
open Template (Field Spec Slot)
open DelegateSet (Row)

def present (out : List Slot) := (out.filter (fun s => s.field.isSome)).map Slot.code

def declared (k : Nat) :=
  ((FormatCheck.select true k).map (fun f => f.fields.map Spec.code)).getD []

def payment := [524291,393217,393225,1179649,327697,131086,393226,1245189,327714]
def account := [262145,327687,131084,458754,458759,131083,131105,131106,1048592,524297]
def trust := [393219,131092,131093]
def mpt := [1376257,524299,327714,458782,65540,131125,458787,458796]

theorem declarations :
    declared DelegatePayment.family.kind = payment ++ common ∧
    declared DelegateAccount.family.kind = account ++ common ∧
    declared DelegateTrust.family.kind = trust ++ common ∧
    declared DelegateMPT.family.kind = mpt ++ common := by decide

def Agrees (cs projected : List Nat) (xs : List Field) :=
  ∀ k ∈ cs, k ∈ projected ↔ k ∈ xs.map Field.code

variable {xs : List Field} {out : List Slot} {k c : Nat} {f : Family}
  {projected cs : List Nat} {d flags : Nat} {row : Option Row}
  {semantic : CommonStages.Early}

theorem rows_iff : (Template.rows xs c).head?.isSome = true ↔ c ∈ xs.map Field.code := by
  have aux (ys : List Field) : ys.head?.isSome = true ↔ ∃ y, y ∈ ys := by
    cases ys <;> simp
  simp [aux,Template.rows,and_assoc]

theorem present_iff (ok : FormatCheck.check true k xs = some (.ok out)) :
    c ∈ present out ↔ c ∈ declared k ∧ c ∈ xs.map Field.code := by
  obtain ⟨fmt,mem,eq,_,rfl⟩ := FormatCheck.accepts_iff.mp ok
  have hit := FormatCheck.select_iff.mpr ⟨mem,eq⟩
  simp only [present,Template.layout,List.mem_map,List.mem_filter,declared,hit,
    Option.map_some,Option.getD_some]
  change _ ↔ c ∈ fmt.fields.map Spec.code ∧ _
  rw [List.mem_map]
  constructor
  · rintro ⟨slot,⟨⟨spec,h,rfl⟩,ok⟩,rfl⟩
    exact ⟨⟨spec,h,rfl⟩,List.mem_map.mp (rows_iff.mp ok)⟩
  rintro ⟨⟨spec,h,rfl⟩,yes⟩
  exact ⟨_,⟨⟨spec,h,rfl⟩,rows_iff.mpr (List.mem_map.mpr yes)⟩,rfl⟩

theorem fields_iff (ok : FormatCheck.check true f.kind xs = some (.ok out))
    (schema : declared f.kind = cs ++ common) (scope : projected ⊆ cs)
    (link : Agrees cs projected xs) :
    fields f row (present out) ↔ fields f row projected := by
  constructor
  · intro pass i hi
    exact pass i ((present_iff ok).mpr ⟨by rw [schema]; exact List.mem_append_left _ (scope hi),
      (link i (scope hi)).mp hi⟩)
  intro pass i hi
  obtain ⟨decl,mem⟩ := (present_iff ok).mp hi
  rw [schema,List.mem_append] at decl
  rcases decl with named|shared
  · exact pass _ ((link i named).mpr mem)
  exact .inl shared

theorem check_iff (ok : FormatCheck.check true f.kind xs = some (.ok out))
    (schema : declared f.kind = cs ++ common) (scope : projected ⊆ cs)
    (link : Agrees cs projected xs) :
    DelegateUtils.check (some d) row f.kind flags (present out) semantic = .success ↔
    DelegateUtils.check (some d) row f.kind flags projected semantic = .success := by
  rw [DelegateFields.check_iff,DelegateFields.check_iff,fields_iff ok schema scope link]

theorem optional {b : Bool} (m : k ∈ cs) : need b k ⊆ cs := by
  cases b <;> simp [need,m]

theorem payment_iff {x : DelegatePayment.Packet} {r : Activation.Rules}
    (ok : FormatCheck.check true 0 xs = some (.ok out))
    (link : Agrees payment (DelegatePayment.codes x) xs) :
    DelegateUtils.check (some d) row 0 x.flags (present out) (DelegatePayment.semantic r row x) =
      .success ↔ DelegatePayment.check d row r x = .success := by
  apply check_iff (f := DelegatePayment.family) ok declarations.1 _ link
  unfold DelegatePayment.codes
  simp only [List.append_subset]
  repeat' apply And.intro
  all_goals first | exact optional (by decide) | simp <;> decide

theorem account_iff {x : DelegateAccount.Packet}
    (ok : FormatCheck.check true 3 xs = some (.ok out))
    (link : Agrees account (DelegateAccount.codes x) xs) :
    DelegateUtils.check (some d) row 3 x.flags.toNat (present out) .success = .success ↔
      DelegateAccount.check d row x = .success := by
  apply check_iff (f := DelegateAccount.family) ok declarations.2.1 _ link
  unfold DelegateAccount.codes
  simp only [List.append_subset]
  repeat' apply And.intro
  all_goals first | exact optional (by decide) | simp <;> decide

theorem trust_iff {x : DelegateTrust.Packet} {l : Option DelegateTrust.Line}
    (ok : FormatCheck.check true 20 xs = some (.ok out))
    (link : Agrees trust (DelegateTrust.codes x) xs) :
    DelegateUtils.check (some d) row 20 x.flags (present out) (DelegateTrust.semantic x l) =
      .success ↔ DelegateTrust.check d row x l = .success := by
  apply check_iff (f := DelegateTrust.family) ok declarations.2.2.1 _ link
  unfold DelegateTrust.codes
  simp only [List.append_subset]
  repeat' apply And.intro
  all_goals first | exact optional (by decide) | simp <;> decide

theorem mpt_iff {x : DelegateMPT.Packet}
    (ok : FormatCheck.check true 56 xs = some (.ok out))
    (link : Agrees mpt (DelegateMPT.codes x) xs) :
    DelegateUtils.check (some d) row 56 x.flags (present out) .success = .success ↔
      DelegateMPT.check d row x = .success := by
  apply check_iff (f := DelegateMPT.family) ok declarations.2.2.2 _ link
  unfold DelegateMPT.codes
  simp only [List.append_subset]
  repeat' apply And.intro
  all_goals first | exact optional (by decide) | simp <;> decide

end XRPL.DelegateFormats
