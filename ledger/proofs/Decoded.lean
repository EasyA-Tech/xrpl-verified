import Nested
import SignedFields
import ObjectOrder
import MptCheck

/-! Composition on decoded transactions. The value identity of sfTransactionType
    must represent its decoded numeric tag. This is a selection of local checks. -/
namespace XRPL.Decoded
open Template Nested
open ObjectOrder (Token)

def check (strict : Bool) (kind : Nat) (cs : List Node) (mpt : Field → Bool) :
    Option (List Slot) :=
  let fields := cs.map top
  match ObjectOrder.check true kind false strict (fields.map Token.field) with
  | .ok (out,[]) =>
    if cs.all inspect && MptCheck.typeIn fields == some kind && !MptCheck.invalidTx fields mpt
      then some out else none
  | _ => none

variable {strict : Bool} {kind : Nat} {cs : List Node} {mpt : Field → Bool} {out : List Slot}

theorem project_inj {xs ys : List Field} (h : xs.map Token.field = ys.map Token.field) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,Token.field.injEq] at h
      rw [h.1,ih h.2]

theorem assembled {fields : List Field} :
    ObjectOrder.check true kind false strict (fields.map Token.field) = .ok (out,[]) ↔
    ObjectOrder.Ordered strict none fields ∧ FormatCheck.check true kind fields = some (.ok out) := by
  rw [ObjectOrder.check_parse_iff]
  constructor
  · rintro ⟨xs,scanned,ok⟩
    obtain ⟨eq,_,ordered,_⟩ := ObjectOrder.top_iff.mp scanned
    have same : fields = xs := project_inj eq
    exact same.symm ▸ And.intro ordered ok
  rintro ⟨ord,ok⟩
  exact ⟨fields,ObjectOrder.top_iff.mpr ⟨rfl,rfl,ord,ObjectOrder.format_nodup ok⟩,ok⟩

theorem steps : check strict kind cs mpt = some out ↔
    (ObjectOrder.Ordered strict none (cs.map top) ∧
      FormatCheck.check true kind (cs.map top) = some (.ok out)) ∧
    (∀ node ∈ cs, inspect node = true) ∧ MptCheck.typeIn (cs.map top) = some kind ∧
      MptCheck.invalidTx (cs.map top) mpt = false := by
  rw [← assembled]
  unfold check
  simp only
  cases ObjectOrder.check true kind false strict ((cs.map top).map Token.field) with
  | error => simp
  | ok pair =>
    obtain ⟨slots,rest⟩ := pair
    cases rest with
    | cons => simp
    | nil =>
      simp only [Except.ok.injEq,Prod.mk.injEq,and_true]
      split <;> simp_all [List.all_eq_true,and_assoc,and_comm,and_left_comm]

theorem exact_iff : check strict kind cs mpt = some out ↔
    ObjectOrder.Ordered strict none (cs.map top) ∧
    Nested.check true kind cs = some out ∧
    MptCheck.typeIn (cs.map top) = some kind ∧
    ∀ x ∈ cs.map top, x.code ∈ MptTable.typed → mpt x = true →
      (kind,x.code) ∈ MptTable.supported := by
  rw [steps,Nested.check_iff,← FormatCheck.accepts_iff]
  simp only [inspect_iff]
  constructor
  · rintro ⟨⟨ord,ok⟩,inner,tag,pass⟩
    exact ⟨ord,⟨inner,ok⟩,tag,(MptCheck.tagged_rules tag ok).mp pass⟩
  rintro ⟨ord,⟨inner,ok⟩,tag,pass⟩
  exact ⟨⟨ord,ok⟩,inner,tag,(MptCheck.tagged_rules tag ok).mpr pass⟩

theorem signing_fields (ok : check strict kind cs mpt = some out) :
    SignedFields.Strict (SignedFields.getSortedFields false out) ∧
    SignedFields.Unique (SignedFields.getSortedFields false out) ∧
    (∃ y ∈ SignedFields.getSortedFields false out, y.code = 458755) ∧
    (∀ x, x ∈ SignedFields.getSortedFields false out ↔
      x ∈ cs.map top ∧ x.code%65536 < 256 ∧ x.code ∉ SigningMask.excluded) := by
  have pass := (steps.mp ok).1.2
  obtain ⟨ord,nd,_,members⟩ := SignedFields.checked_fields pass false
  exact ⟨ord,nd,SignedFields.signing_key pass,by simpa using members⟩

theorem fee (ok : check strict kind cs mpt = some out) :
    ∃ fee, rows (cs.map top) 393224 = [fee] ∧ mpt fee = false := by
  obtain ⟨_,_,tag,rules⟩ := exact_iff.mp ok
  exact MptCheck.fee_non_mpt (MptCheck.eligible_iff.mpr
    ⟨kind,tag,⟨out,(steps.mp ok).1.2⟩,rules⟩)

theorem encodable {x : Node} (ok : visit x = true) :
    Catalog.encodable (top x).code = true := by
  have localRule := ((visit_iff x).mp ok).1
  cases x with
  | scalar f => exact localRule.2.1
  | object f cs =>
    have h : InnerTable.objects.all Catalog.encodable = true := by decide
    exact List.all_eq_true.mp h _ localRule.1
  | array f cs =>
    have h : InnerTable.arrays.all Catalog.encodable = true := by decide
    exact List.all_eq_true.mp h _ localRule.1

theorem binary (ok : check strict kind cs mpt = some out) :
    ∀ x ∈ cs.map top, x.code % 65536 < 256 := by
  intro x hx
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hx
  have h := encodable (tree_iff.mpr ((inspect_iff n).mp ((steps.mp ok).2.1 n mem)).2)
  exact (of_decide_eq_true h).2.2.2

theorem full_order (ok : check true kind cs mpt = some out) :
    SignedFields.getSortedFields true out = cs.map top ∧
      SignedFields.getSortedFields false out = (cs.map top).filter SignedFields.signed := by
  obtain ⟨ordered,template⟩ := (steps.mp ok).1
  have original : SignedFields.Strict (cs.map top) := by
    have ord : ((cs.map top).map Field.code).Pairwise (· < ·) := ordered rfl
    exact List.pairwise_map.mp ord
  have same : SignedFields.eligible true (cs.map top) = cs.map top := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact (SignedFields.included ..).mpr ⟨binary ok x hx,Or.inl rfl⟩
  obtain ⟨strict,_,perm,_⟩ := SignedFields.checked_fields template true
  rw [same] at perm
  have eq := SignedFields.strict_equality strict original perm
  exact ⟨eq,by rw [SignedFields.signing_projection template,eq]⟩

end XRPL.Decoded
