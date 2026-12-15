import NativeMix
import AccountDelete

/-! Successful AccountDelete at the final transfer, after fees and all
    admissible directory cleanup. Retain only the required account fields. -/
namespace XRPL.NativeErase
open NativeMix
open RootCodec (Row)
open EscrowTrace (Roster sum_edit)
open DeleteEligibility (Tx Snapshot)
open AccountDelete (Apply effect)

def clear (s : World) (src : Nat) :=
  {s with core := {s.core with accounts := fun i => if i = src then none else s.core.accounts i}}

def dest (x : Row) (a : Apply) :=
  {x with flags := (effect a).destination.flags.toNat, balance := (effect a).destination.balance}

def erase (s : World) (tx : Tx) (x : Row) (a : Apply) :=
  write (clear s tx.src.toNat) tx.dst.toNat (dest x a)

structure Witness (r : Roster) (s : World) (tx : Tx) (x y : Row) (a : Apply) : Prop where
  accounts : Pair r s tx.src.toNat tx.dst.toNat x y
  srcAmount : a.srcAccount.balance = x.balance
  dstAmount : a.dstAccount.balance = y.balance
  srcFlags : a.srcAccount.flags.toNat = x.flags
  dstFlags : a.dstAccount.flags.toNat = y.flags
  result : ∃ rules ctx base v, AccountDelete.Consistent v a ∧
    AccountDelete.result rules tx ctx base v a = some 0

variable {s : World} {r : Roster} {src : Nat} {x y : Row} {tx : Tx} {a : Apply}

theorem clear_total (atSrc : s.core.accounts src = some x) (watch : src ∈ r.people) :
    total r (clear s src) = total r s - x.balance := by
  have loss : liquid r (clear s src) = liquid r s + (-x.balance) := by
    apply sum_edit _ _ src _ _ _ _ r.distinct watch
    · simp [drops,clear,atSrc]
      omega
    · intro i ne
      simp [drops,clear,ne]
  rw [total,loss,total]
  change liquid r s + _ + escrowed r s + reserved r s = _
  omega

theorem erased (ok : Witness r s tx x y a) :
    (erase s tx y a).core.accounts tx.src.toNat = none ∧
    (erase s tx y a).core.accounts tx.dst.toNat = some (dest y a) ∧
    (∀ i, i ≠ tx.src.toNat → i ≠ tx.dst.toNat →
       (erase s tx y a).core.accounts i = s.core.accounts i) := by
  have ne := ok.accounts.distinct
  refine ⟨?_,read_back ..,?_⟩
  · simp [erase,write,clear,ne]
  · intro i ns nd
    simp [erase,write,clear,ns,nd]

theorem delivered (ok : Witness r s tx x y a) :
    (dest y a).balance = x.balance + y.balance ∧ (effect a).delivered = x.balance := by
  simp [dest,effect,ok.srcAmount,ok.dstAmount,Int.add_comm]

theorem unchanged (ok : Witness r s tx x y a) : total r (erase s tx y a) = total r s := by
  have right : (clear s tx.src.toNat).core.accounts tx.dst.toNat = some y := by
    simp [clear,ok.accounts.distinct.symm,ok.accounts.destination]
  rw [erase,update right ok.accounts.watches.2,clear_total ok.accounts.source ok.accounts.watches.1,
      (delivered ok).1]
  omega

end XRPL.NativeErase
