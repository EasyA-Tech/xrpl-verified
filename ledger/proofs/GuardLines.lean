import FreezeLines
import GuardTerms

/-! Bit-vector guard results for the trust-line finalizers. -/
namespace XRPL.GuardLines
open InvariantCleanup (target)
open FreezeLines
open GuardTerms

/-- Unrepresentable mathematical tags use an untested sentinel. -/
def encode (k : Nat) : BitVec 16 := if k < 65536 then BitVec.ofNat 16 k else 0

theorem tag (k : Nat) (n : BitVec 16) (h : n ≠ 0) :
    (encode k == n) = (k == n.toNat) := by
  have le := n.isLt
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq,encode]
  split
  · rename_i lt
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  · exact iff_of_false (Ne.symm h) (by omega)

def issue (fix prior : Bool) (e : Row) :=
  line_issue prior fix (e.2.line.lowAsset == some 0) (e.2.line.highAsset == some 0)
    (encode (target e.1)) == 0

def freeze (fix prior : Bool) (e : Row) :=
  line_freeze prior fix (encode (target e.1)) e.2.line.flags == 0

def step (fix : Bool) (bad : Line → Bool) (prior : Bool) (e : Row) :=
  if target e.1 == 114 then update fix bad prior e.2.line else prior

theorem zero (b : Bool) : ((if !b then 1#64 else 0#64) == 0) = b := by
  cases b <;> decide

theorem steps (fix prior : Bool) (e : Row) :
    issue fix prior e = step fix xrp prior e ∧ freeze fix prior e = step fix unpaired prior e := by
  have h : (encode (target e.1) == 114#16) = (target e.1 == 114) :=
    tag _ _ (by decide)
  simp only [issue,freeze,line_issue,line_freeze,h,zero,step,update]
  cases fix <;> simp only [Bool.false_and,Bool.false_or,Bool.true_and,Bool.false_eq_true,
    if_false,if_true] <;> exact ⟨rfl,rfl⟩

theorem equivalent (fix : Bool) (bad : Line → Bool) (es : List Row) (prior : Bool) :
    es.foldl (step fix bad) prior = (lines es).foldl (update fix bad) prior := by
  induction es generalizing prior with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    unfold lines
    cases h : target e.1 == 114 <;> simp [step,h]

theorem finalizers (fix : Bool) (es : List Row) :
    (!es.foldl (issue fix) false) = noXRP fix es ∧
    (!es.foldl (freeze fix) false) = noDeep fix es := by
  have i : issue fix = step fix xrp := funext fun p => funext fun e => (steps fix p e).1
  have f : freeze fix = step fix unpaired := funext fun p => funext fun e => (steps fix p e).2
  rw [i,f,equivalent,equivalent]
  exact ⟨rfl,rfl⟩

end XRPL.GuardLines
