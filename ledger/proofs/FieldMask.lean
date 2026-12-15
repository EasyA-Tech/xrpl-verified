import FieldTerms
import FixedTable
import AmountWalk
import GuardLines

/-! The 36 distinct release fields used by NoModifiedUnmodifiableFields.
    The same index may be used in several type-specific checks. -/
namespace XRPL.FieldMask
open FixedTable
open FieldTerms (field_delta)

abbrev Word := BitVec 64
def bits (f : Nat → Bool) : Word := (BitVec.ofBoolListLE (codes.map f)).setWidth 64

theorem read_bit (f : Nat → Bool) (i : Nat) (bound : i < 64) :
    (bits f).getLsbD i = (codes[i]?.map f).getD false := by
  simp [bits,BitVec.getLsbD_setWidth,bound,List.getD]

theorem either (p q : Nat → Bool) :
    (bits p &&& bits q) ≠ 0 ↔ ∃ k ∈ codes, p k = true ∧ q k = true := by
  have eq : (bits p &&& bits q) = 0 ↔
      ∀ i, i < 64 → ((codes[i]?.map p).getD false && (codes[i]?.map q).getD false) = false := by
    rw [BitVec.eq_of_getLsbD_eq_iff]
    simp only [BitVec.getLsbD_and,show ∀ j, (0 : Word).getLsbD j = false from by intro j; simp]
    constructor
    · intro h i b
      rw [← read_bit p i b,← read_bit q i b]; exact h i b
    intro h i b
    rw [read_bit p i b,read_bit q i b]; exact h i b
  rw [Ne,eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro missing
    apply h
    intro i _
    cases hit : codes[i]? with
    | none => rfl
    | some k =>
      have m : k ∈ codes := List.mem_of_getElem? hit
      cases a : p k <;> cases b : q k <;> first | exact (missing ⟨k,m,a,b⟩).elim | simp [a,b]
  · rintro ⟨k,m,a,b⟩ h
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    have bound : i < 64 := by have := FixedTable.size; omega
    have z := h i bound
    simp [List.getElem?_eq_getElem lt,a,b] at z

theorem masks :
    bits common.contains = commonMask ∧ bits broker.contains = brokerMask ∧
    bits later.contains = laterMask ∧ bits loan.contains = loanMask ∧
    bits vault.contains = vaultMask := by decide

theorem tested : common.all codes.contains = true ∧ broker.all codes.contains = true ∧
    later.all codes.contains = true ∧ loan.all codes.contains = true ∧
    vault.all codes.contains = true := by decide

theorem masked {ks : List Nat} {mask : Word} (known : ks.all codes.contains = true)
    (encoded : bits ks.contains = mask) (p : Nat → Bool) :
    ((bits p &&& mask) != 0) = ks.any p := by
  apply Bool.eq_iff_iff.mpr
  rw [← encoded,bne_iff_ne,either,List.any_eq_true]
  constructor
  · rintro ⟨k,_,h,x⟩
    exact ⟨k,List.contains_iff.mp x,h⟩
  rintro ⟨k,m,h⟩
  exact ⟨k,List.contains_iff.mp (List.all_eq_true.mp known k m),h,List.contains_iff.mpr m⟩

def changed (old new : Option Nat) := field_delta old.isSome new.isSome (old == new) == 1

theorem change_iff (old new : Option Nat) :
    changed old new = true ↔ old ≠ new := by
  rw [changed,beq_iff_eq,FieldTerms.delta]
  cases old <;> cases new <;> simp

theorem absent (v : Option Nat) :
    changed none v = v.isSome ∧ changed v none = v.isSome := by
  cases v <;> exact ⟨rfl,rfl⟩

theorem present (x y : Nat) : changed (some x) (some y) = (x != y) := by
  apply Bool.eq_iff_iff.mpr
  simp [change_iff]

theorem identity (v : Option Nat) : changed v v = false := by
  simp [← Bool.not_eq_true,change_iff]

theorem sets (f : Nat → Bool) :
    (((bits f &&& 3#64) != 0#64) = common.any f) ∧
    (((bits f &&& 2044#64) != 0#64) = broker.any f) ∧
    (((bits f &&& 2048#64) != 0#64) = later.any f) ∧
    (((bits f &&& 268431372#64) != 0#64) = loan.any f) ∧
    (((bits f &&& 68451041484#64) != 0#64) = vault.any f) :=
  ⟨masked tested.1 masks.1 f,masked tested.2.1 masks.2.1 f,
    masked tested.2.2.1 masks.2.2.1 f,masked tested.2.2.2.1 masks.2.2.2.1 f,
    masked tested.2.2.2.2 masks.2.2.2.2 f⟩

end XRPL.FieldMask
