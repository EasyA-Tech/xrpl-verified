import VaultTerms
import InvariantVault
import InvariantWords

/-! The six ABI formulas regenerated from symbolic-execution contracts. -/
namespace XRPL.VaultWords
open InvariantWords (word fits W exact_word)
open VaultPhase (Dates Phase gap expired phase Within)
open VaultTerms VaultData
open LoanSchedule (U32)
open VaultJournal (Delta Scan)
open VaultMath (Asset native)
open VaultDelta (recover normalize plus)
open FreezeLines (ID)

def bit (b : Bool) : W := if b then 1 else 0

theorem bits (b : Bool) : bit b = 1 ↔ b = true := by cases b <;> decide

theorem period (s r : U32) : vault_gap s r = bit (gap s r) := by
  have lo : s.toNat + 180 < 2^64 := by have := s.isLt; omega
  have hi : s.toNat + 946708560 < 2^64 := by have := s.isLt; omega
  have ext (v : U32) : (v.zeroExtend 64).toNat = v.toNat := by simp; apply Nat.mod_eq_of_lt; have := v.isLt; omega
  have le : ((s.zeroExtend 64) + 180#64).toNat = s.toNat + 180 := by
    rw [BitVec.toNat_add,ext]; exact Nat.mod_eq_of_lt lo
  have lt : ((s.zeroExtend 64) + 946708560#64).toNat = s.toNat + 946708560 := by
    rw [BitVec.toNat_add,ext]; exact Nat.mod_eq_of_lt hi
  simp only [vault_gap,BitVec.ult,ext,le,lt,bit,gap,VaultPhase.minimum,VaultPhase.maximum,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt,decide_eq_true_eq]
  rfl

theorem widened (s r : U32) : vault_gap s r = 1 ↔ Within s r := by
  rw [period,bits,VaultPhase.duration]

theorem expiry (n s : U32) (h i : Bool) :
    vault_expired n h s i = bit (expired n (if h then some s else none) i) := by
  cases h <;> cases i <;> simp [bit,vault_expired,expired,BitVec.ult,BitVec.lt_def,BitVec.le_def]

def stage : Phase → W
  | .noPhase => 0
  | .subscription => 1
  | .investment => 2
  | .redemption => 3

theorem stages (n s r : U32) (kind : BitVec 8) (k a b : Bool) :
    vault_phase n k kind a s b r =
      stage (phase n ⟨k && kind == 1,if a then some s else none,if b then some r else none⟩) := by
  cases a <;> cases b <;>
    simp [phase,expired,vault_phase,BitVec.ult,BitVec.lt_def,BitVec.le_def] <;>
    (repeat' split) <;> first | rfl | contradiction | omega

theorem calendar (n : U32) (d : Dates) :
    vault_phase n d.closed 1 d.sub.isSome (d.sub.getD 0) d.red.isSome (d.red.getD 0) =
    stage (phase n d) := by
  rw [stages]
  cases d with
  | mk closed sub red => cases sub <;> cases red <;> simp

theorem zero {z : Int} (ok : fits z) : (word z == 0#64) = (z == 0) := by
  have e : word z = 0#64 ↔ z = 0 := by
    constructor
    · intro h; rw [← exact_word ok,h]; rfl
    intro h; rw [h]; rfl
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,e])

def removed (c : Context) (v : Vault) (q : Option Shares) :=
  vault_remove (BitVec.ofNat 16 c.tx) (enforce c) q.isSome
    (q.elim 0 Shares.total) (word v.total) (word v.available)

theorem deletion (c : Context) (s : Scan) (v : Vault) (size : c.tx < 65536)
    (t : fits v.total) (a : fits v.available) :
    removed c v (VaultBalance.find s.oldS v.share) = bit (InvariantVault.deleted c s v) := by
  have code : (BitVec.ofNat 16 c.tx == 67#16) = (c.tx == 67) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro e
      have eq := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show c.tx < 2^16 from size)] at eq
      exact eq
    intro e; rw [e]
  unfold removed vault_remove
  rw [code, zero t, zero a]
  cases h : VaultBalance.find s.oldS v.share <;>
    by_cases u : c.tx = 67 <;>
    simp [bit,InvariantVault.deleted,VaultBalance.empty,h,u,Bool.and_comm,Bool.and_left_comm,
      Bool.and_assoc,and_assoc,and_comm,and_left_comm]

end XRPL.VaultWords
