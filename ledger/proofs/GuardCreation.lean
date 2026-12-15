import InvariantPseudo
import InvariantView
import GuardTerms

/-! Conversion from decoded rows to the generated fixed-width guard terms. -/
namespace XRPL.GuardCreation
open InvariantCreation (Row State visit created marked mode ordinary pseudo)
open Activation (Rules enabled)
open InvariantCleanup (target)

def Fits (s : State) := s.sequence < 2^32 ∧ s.flags < 2^32
def Width (e : Row) :=
  target e.1 < 2^16 ∧ (created e = true → e.2.sequence < 2^32 ∧ e.2.flags < 2^32)

def rawCount (n : BitVec 32) (e : Row) :=
  GuardTerms.create_count e.1.edit.before.isNone (BitVec.ofNat 16 (target e.1)) n

/-- The compiled term supplies the count. Field latching uses the source
    visitor's predicate separately. -/
def step (s : State) (e : Row) : State :=
  let n := (rawCount s.count e).extractLsb 31 0
  if created e then ⟨n,e.2.sequence,marked e,e.2.flags⟩ else {s with count := n}

def finish (r : Rules) (tx height : Nat) (rc : Int) (s : State) :=
  GuardTerms.create_check s.count (BitVec.ofNat 32 s.sequence) (BitVec.ofNat 32 s.flags)
    (BitVec.ofNat 32 height) s.marked (ordinary.contains tx) (pseudo.contains tx) (rc == 0)
    (enabled r AmendmentTable.featureSingleAssetVault.id)
    (enabled r AmendmentTable.featureLendingProtocol.id)

def raw (r : Rules) (tx height : Nat) (rc : Int) (es : List Row) :=
  finish r tx height rc (es.foldl step {})

def check (r : Rules) (tx height : Nat) (rc : Int) (es : List Row) :=
  raw r tx height rc es == 1

variable {s : State} {e : Row} {es : List Row}
variable {r : Rules} {tx height : Nat} {rc : Int}

theorem narrow_eq {w x y : Nat} (a : x < 2^w) (b : y < 2^w) :
    (BitVec.ofNat w x == BitVec.ofNat w y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,BitVec.toNat_eq]
  simp [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

theorem count_eq (tag : target e.1 < 2^16) (s : State) :
    rawCount s.count e = (visit s e).count.zeroExtend 64 := by
  have u : (BitVec.ofNat 16 (target e.1) == 97#16) = (target e.1 == 97) :=
    narrow_eq tag (y := 97) (by decide)
  simp only [rawCount,GuardTerms.create_count,u,visit,created]
  split <;> rfl

theorem extract (n : BitVec 32) : (n.zeroExtend 64).extractLsb 31 0 = n := by
  rw [BitVec.toNat_eq]
  simp
  exact Nat.mod_eq_of_lt n.isLt

theorem step_eq (tag : target e.1 < 2^16) (s : State) : step s e = visit s e := by
  simp only [step,count_eq tag,extract,visit]
  split <;> rfl

theorem preserve (input : Fits s) (width : Width e) : Fits (visit s e) := by
  rw [visit]
  split
  · exact width.2 (by assumption)
  exact input

theorem fold_eq (width : ∀ e ∈ es, Width e) (input : Fits s) :
    es.foldl step s = es.foldl visit s ∧ Fits (es.foldl visit s) := by
  induction es generalizing s with
  | nil => exact ⟨rfl,input⟩
  | cons a as ih =>
    have head := width a List.mem_cons_self
    rw [List.foldl_cons,List.foldl_cons,step_eq head.1]
    exact ih (fun e h => width e (List.mem_cons_of_mem _ h)) (preserve input head)

theorem finish_eq (input : Fits s) (h : height < 2^32) :
    finish r tx height rc s =
      if InvariantCreation.finalize r tx height rc s then 1#64 else 0#64 := by
  have eq : (BitVec.ofNat 32 s.sequence == 0#32) = (s.sequence == 0) :=
    narrow_eq input.1 (y := 0) (by decide)
  have m : (BitVec.ofNat 32 s.flags == 26214400#32) = (s.flags == InvariantCreation.mask) :=
    narrow_eq input.2 (y := InvariantCreation.mask) (by decide)
  simp only [finish,GuardTerms.create_check,eq,m,narrow_eq input.1 h,
    show (enabled r AmendmentTable.featureSingleAssetVault.id ||
        enabled r AmendmentTable.featureLendingProtocol.id) = mode r by rfl,InvariantCreation.finalize]
  by_cases zero : s.count = 0#32
  · simp [zero]
  by_cases one : s.count = 1#32
  · have small : ¬1 < s.count.toNat := by rw [one]; decide
    cases sm : s.marked <;> cases f : mode r <;>
      simp [small,zero,one,sm,f,show ¬ 1 < (1#32).toNat by decide,and_assoc,and_left_comm,and_comm]
  have large : 1 < s.count.toNat := by
    have nz : s.count.toNat ≠ 0 := by intro z; exact zero ((BitVec.toNat_eq ..).mpr z)
    have ne : s.count.toNat ≠ 1 := by intro z; exact one ((BitVec.toNat_eq ..).mpr z)
    omega
  simp [zero,one,large]

theorem word_eq (width : ∀ e ∈ es, Width e) (h : height < 2^32) :
    raw r tx height rc es =
      if InvariantCreation.check r tx height rc es then 1#64 else 0#64 := by
  obtain ⟨same,fits⟩ := fold_eq width (s := {}) (by unfold Fits; decide)
  rw [raw,same,finish_eq fits h]
  rfl

theorem check_eq (width : ∀ e ∈ es, Width e) (h : height < 2^32) :
    check r tx height rc es = InvariantCreation.check r tx height rc es := by
  rw [check,word_eq width h]
  cases InvariantCreation.check r tx height rc es <;> rfl

theorem check_iff (width : ∀ e ∈ es, Width e) (h : height < 2^32)
    (size : es.length < 2^32) :
    check r tx height rc es = true ↔
      InvariantCreation.creations es = [] ∨
      ∃ e, InvariantCreation.creations es = [e] ∧ InvariantCreation.Allowed r tx height rc e := by
  rw [check_eq width h,InvariantCreation.check_iff size]

theorem count_exact (width : ∀ e ∈ es, Width e) (size : es.length < 2^32) :
    (es.foldl step ({} : State)).count.toNat = (InvariantCreation.creations es).length := by
  rw [(fold_eq width (s := {}) (by unfold Fits; decide)).1,InvariantCreation.exact_count size]

theorem catalog_width (known : InvariantCleanup.typeOK e.1 = true) :
    target e.1 < 2^16 := by
  have all : Catalog.entries.all (fun k => decide (k < 2^16)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all _ ((InvariantCleanup.type_iff _).mp known).2)

theorem finalizers (r : Rules) (tx height : Nat) (rc : Int) (es : List Row)
    (h : height < 2^32)
    (known : ∀ e ∈ es, InvariantCleanup.typeOK e.1 = true)
    (fields : ∀ e ∈ es, created e = true → e.2.sequence < 2^32 ∧ e.2.flags < 2^32) :
    check r tx height rc es = InvariantCreation.check r tx height rc es :=
  check_eq (fun e mem => ⟨catalog_width (known e mem),fields e mem⟩) h

open InvariantView (Context Attempt Ready records)
variable {x : Context} {t : Attempt} {fee : Int}

theorem view_width (aligned : es.map Prod.fst = records x t)
    (known : (records x t).all InvariantCleanup.typeOK = true)
    (fields : ∀ e ∈ es, created e = true → e.2.sequence < 2^32 ∧ e.2.flags < 2^32) :
    ∀ e ∈ es, Width e := by
  intro e mem
  have m : e.1 ∈ records x t := by rw [← aligned]; exact List.mem_map_of_mem mem
  exact ⟨catalog_width (List.all_eq_true.mp known _ m),fields e mem⟩

theorem view_size (aligned : es.map Prod.fst = records x t) (ok : Ready x t rc fee) :
    es.length < 2^32 := by
  rw [← List.length_map (f := Prod.fst),aligned,InvariantView.records_count]
  exact ok.size

theorem creation_live (aligned : es.map Prod.fst = records x t) (ok : Ready x t rc fee)
    (mem : e ∈ es) (new : created e = true) : e.1.edit.deleted = false := by
  have m : e.1 ∈ records x t := by rw [← aligned]; exact List.mem_map_of_mem mem
  cases removed : e.1.edit.deleted with
  | false => rfl
  | true =>
    have before := InvariantView.deleted_before ok _ m removed
    cases prior : e.1.edit.before <;> simp [created,prior] at new before

/-- The height and decoded field widths are additional input conditions.
    Readiness excludes the simultaneous new-row and erased-row case. -/
theorem view_new (aligned : es.map Prod.fst = records x t) (ok : Ready x t rc fee)
    (h : height < 2^32) (known : (records x t).all InvariantCleanup.typeOK = true)
    (fields : ∀ e ∈ es, created e = true → e.2.sequence < 2^32 ∧ e.2.flags < 2^32)
    (pass : check x.rules x.tx height rc es = true) (mem : e ∈ es) (new : created e = true) :
    e.1.edit.deleted = false ∧ InvariantCreation.creations es = [e] ∧
      InvariantCreation.Allowed x.rules x.tx height rc e := by
  rw [check_eq (view_width aligned known fields) h] at pass
  exact ⟨creation_live aligned ok mem new,
    InvariantCreation.creation_allowed (view_size aligned ok) pass mem new⟩

theorem view_pseudo {v : InvariantPseudo.View}
    (aligned : es.map Prod.fst = records x t) (ok : Ready x t rc fee)
    (h : height < 2^32) (known : (records x t).all InvariantCleanup.typeOK = true)
    (fields : ∀ e ∈ es, created e = true → e.2.sequence < 2^32 ∧ e.2.flags < 2^32)
    (pass : check x.rules x.tx height rc es = true)
    (valid : InvariantPseudo.check x.rules v es = true)
    (onMode : InvariantPseudo.enforce x.rules = true)
    (mem : e ∈ es) (new : created e = true) (mark : marked e = true) :
    rc = 0 ∧ x.tx ∈ pseudo ∧ e.2.sequence = 0 ∧ e.2.flags = InvariantCreation.mask ∧
    (InvariantPseudo.kinds e).length = 1 ∧ e.2.regularKey = false ∧
    InvariantCleanup.noSponsor e.1.facts = true := by
  rw [check_eq (view_width aligned known fields) h] at pass
  exact InvariantPseudo.combined (view_size aligned ok) pass valid onMode mem new
    (creation_live aligned ok mem new) mark

end XRPL.GuardCreation
