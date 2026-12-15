import InvariantCleanup

/-! ValidNewAccountRoot. The fields are read at the visited key. -/
namespace XRPL.InvariantCreation
open Activation (Rules enabled)
open InvariantCleanup (Event target)

/-- Decoded fields beyond the shared Event. Read only on the relevant type
    and branch. Account identifiers and ledger indexes use natural numbers. -/
structure Fields where
  sequence : Nat := 0
  oldSequence : Nat := 0
  flags : Nat := 0
  regularKey : Bool := false
  formerAccount : Option Nat := none
  owner : Option Nat := none
  oldIndexes : List Nat := []
  indexes : List Nat := []

abbrev Row := Event × Fields

def ordinary : List Nat := [0,45,46]
def pseudo : List Nat := [35,65,74]
def creators := ordinary ++ pseudo
def mask := 0x00100000 ||| 0x00800000 ||| 0x01000000

def marked (e : Row) := InvariantCleanup.pseudo.any e.1.facts.present
def mode (r : Rules) := enabled r AmendmentTable.featureSingleAssetVault.id ||
  enabled r AmendmentTable.featureLendingProtocol.id

def created (e : Row) := e.1.edit.before.isNone && target e.1 == 97
def creations (es : List Row) := es.filter created

structure State where
  count : BitVec 32 := 0
  sequence : Nat := 0
  marked : Bool := false
  flags : Nat := 0

def add (s : State) (e : Row) : State :=
  ⟨s.count + 1,e.2.sequence,marked e,e.2.flags⟩

def visit (s : State) (e : Row) := if created e then add s e else s

def finalize (r : Rules) (tx height : Nat) (rc : Int) (s : State) : Bool :=
  if s.count = 0 then true
  else if 1 < s.count.toNat then false
  else if (ordinary.contains tx || pseudo.contains tx) && rc == 0 then
    let special := s.marked && mode r
    if special && !pseudo.contains tx then false
    else if s.sequence != (if special then 0 else height) then false
    else if special && s.flags != mask then false
    else true
  else false

def check (r : Rules) (tx height : Nat) (rc : Int) (es : List Row) : Bool :=
  finalize r tx height rc (es.foldl visit {})

def Allowed (r : Rules) (tx height : Nat) (rc : Int) (e : Row) : Prop :=
  rc = 0 ∧ tx ∈ creators ∧
    (if marked e && mode r then tx ∈ pseudo ∧ e.2.sequence = 0 ∧ e.2.flags = mask
     else e.2.sequence = height)

variable {r : Rules} {tx height : Nat} {rc : Int} {es : List Row} {e : Row}

theorem mask_value : mask = 0x01900000 := by decide

theorem creators_iff : tx ∈ creators ↔
    tx = 0 ∨ tx = 45 ∨ tx = 46 ∨ tx = 35 ∨ tx = 65 ∨ tx = 74 := by
  simp [creators,ordinary,pseudo]

theorem filtered (es : List Row) (s : State) :
    es.foldl visit s = (creations es).foldl add s := by
  induction es generalizing s with
  | nil => rfl
  | cons a as ih =>
    unfold creations at *
    cases c : created a <;> simp [visit,c,ih]

theorem counted (es : List Row) (s : State) :
    (es.foldl add s).count = s.count + BitVec.ofNat 32 es.length := by
  induction es generalizing s with
  | nil => simp
  | cons a as ih =>
    simp [ih,add,BitVec.ofNat_add,BitVec.add_assoc]
    rw [BitVec.add_comm (1#32)]

theorem exact_count (size : es.length < 2^32) :
    (es.foldl visit ({} : State)).count.toNat = (creations es).length := by
  have n : (creations es).length < 2^32 := Nat.lt_of_le_of_lt (List.length_filter_le ..) size
  rw [filtered,counted]
  simp [Nat.mod_eq_of_lt n]

theorem singleton :
    finalize r tx height rc (add {} e) = true ↔ Allowed r tx height rc e := by
  have small : ¬1 < (1#32).toNat := by decide
  by_cases m : marked e = true <;> by_cases a : mode r = true <;>
    simp [finalize,add,small,Allowed,creators,m,a,and_assoc,and_left_comm,and_comm]

theorem check_iff (size : es.length < 2^32) :
    check r tx height rc es = true ↔
      creations es = [] ∨ ∃ a, creations es = [a] ∧ Allowed r tx height rc a := by
  cases h : creations es with
  | nil => simp [check,filtered,h,finalize]
  | cons a as =>
    cases as with
    | nil => simp [check,filtered,h]; exact singleton
    | cons b bs =>
      have cnt := exact_count size
      rw [h,List.length_cons,List.length_cons] at cnt
      have many : 1 < (es.foldl visit ({} : State)).count.toNat := by omega
      have nz : (es.foldl visit ({} : State)).count ≠ 0 := by
        intro z
        rw [z] at many
        contradiction
      unfold check finalize
      rw [if_neg nz,if_pos many]
      simp

theorem unique_creation (size : es.length < 2^32) (ok : check r tx height rc es = true) :
    (creations es).length ≤ 1 := by
  rcases (check_iff size).mp ok with z|⟨a,h,_⟩
  · simp [z]
  simp [h]

theorem creation_allowed (size : es.length < 2^32) (ok : check r tx height rc es = true)
    (mem : e ∈ es) (new : created e = true) :
    creations es = [e] ∧ Allowed r tx height rc e := by
  have hit : e ∈ creations es := List.mem_filter.mpr ⟨mem,new⟩
  rcases (check_iff size).mp ok with z|⟨a,h,yes⟩
  · simp [z] at hit
  simp [h] at hit
  subst a
  exact ⟨h,yes⟩

theorem no_creation (size : es.length < 2^32) (ok : check r tx height rc es = true)
    (no : rc ≠ 0 ∨ tx ∉ creators) : creations es = [] := by
  rcases (check_iff size).mp ok with z|⟨a,_,yes⟩
  · exact z
  exact (no.elim (fun h => h yes.1) (fun h => h yes.2.1)).elim

theorem special_required (size : es.length < 2^32) (ok : check r tx height rc es = true)
    (mem : e ∈ es) (new : created e = true) (mark : marked e = true)
    (active : mode r = true) :
    rc = 0 ∧ tx ∈ pseudo ∧ e.2.sequence = 0 ∧ e.2.flags = mask := by
  have h := (creation_allowed size ok mem new).2
  exact ⟨h.1,by simpa [mark,active] using h.2.2⟩

theorem normal_sequence (size : es.length < 2^32) (ok : check r tx height rc es = true)
    (mem : e ∈ es) (new : created e = true)
    (normal : marked e = false ∨ mode r = false) : e.2.sequence = height := by
  have h := (creation_allowed size ok mem new).2.2.2
  rcases normal with off|off <;> simpa [off] using h

theorem payment (size : es.length < 2^32) (ok : check r 0 height rc es = true)
    (mem : e ∈ es) (new : created e = true) :
    rc = 0 ∧ e.2.sequence = height ∧ (mode r = true → marked e = false) := by
  have h := (creation_allowed size ok mem new).2
  rw [Allowed] at h
  have no : ¬ (marked e && mode r) = true := by
    intro hm
    have hp := h.2.2
    simp [hm,pseudo] at hp
  exact ⟨h.1,by simpa only [if_neg no] using h.2.2,by
    intro m
    simpa [m] using no⟩

theorem reorder_success {other : List Row} (p : es.Perm other) (size : es.length < 2^32)
    (ok : check r tx height rc es = true) :
    check r tx height rc other = true := by
  have sub : (creations other).Perm (creations es) := p.symm.filter created
  apply (check_iff (by rw [← p.length_eq]; exact size)).mpr
  rcases (check_iff size).mp ok with no|⟨a,one,valid⟩
  · rw [no] at sub
    exact Or.inl sub.eq_nil
  rw [one] at sub
  exact Or.inr ⟨a,sub.eq_singleton,valid⟩

theorem order_independent {other : List Row} (p : es.Perm other) (size : es.length < 2^32) :
    check r tx height rc es = check r tx height rc other :=
  Bool.eq_iff_iff.mpr ⟨reorder_success p size,
    reorder_success p.symm (by rw [← p.length_eq]; exact size)⟩

theorem exactly_one (size : es.length < 2^32)
    (new : creations es = [e]) :
    check r tx height rc es = true ↔
      rc = 0 ∧ ((marked e = true ∧ mode r = true ∧ tx ∈ pseudo ∧
         e.2.sequence = 0 ∧ e.2.flags = mask) ∨
      ((marked e = false ∨ mode r = false) ∧ tx ∈ creators ∧ e.2.sequence = height)) := by
  rw [check_iff size,new]
  cases m : marked e <;> cases b : mode r <;> simp [Allowed,m,b]
  exact fun _ h _ _ => List.mem_append.mpr (Or.inr h)

end XRPL.InvariantCreation
