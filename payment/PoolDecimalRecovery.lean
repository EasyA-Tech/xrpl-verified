import PoolSwapDivision
import IouAmountGrow

namespace XRPL.PoolDecimalRecovery
open IouAmount (Scale Slot grow nonempty)
open IouAmountGrow (next next_guard step)
open PoolDecimalDown (value expand)

def exactGap (v : Slot) := value (v.q*10^16 - v.g.digits) v.e

variable {v : Slot} {s : Scale} {n : Nat}

theorem next_positive (p : 0 < v.q) (u : v.g.digits < 10^16) :
    0 < (next v).q := by simp only [next]; omega

theorem move (p : 0 < v.q) (u : v.g.digits < 10^16) (l : -255 ≤ v.e) :
    exactGap (next v) = exactGap v := by
  have eq : (next v).q*10^16 - (next v).g.digits = (v.q*10^16 - v.g.digits)*10 := by
    simp only [next,IouAmount.pop]
    omega
  rw [exactGap,exactGap,eq]
  exact expand _ 1 (by omega)

theorem recover (s : Scale) (p : 0 < v.q) (u : v.g.digits < 10^16)
    (l : -256 ≤ v.e - n) :
    let w := grow ⟨s,.down⟩ n v
    exactGap w = exactGap v ∧ 0 < w.q ∧ w.g.digits < 10^16 ∧ v.e - n ≤ w.e ∧
    (nonempty v.g = false → nonempty w.g = false) := by
  induction n generalizing v with
  | zero => exact ⟨rfl,p,u,by simp [grow],fun h => h⟩
  | succ n ih =>
    rw [step]
    split
    · have recov := ih (next_positive p u) (next_guard v)
        (by simp only [next]; omega)
      refine ⟨recov.1.trans (move p u (by omega)),recov.2.1,recov.2.2.1,?_,?_⟩
      · have t := recov.2.2.2.1
        simp only [next] at t ⊢
        omega
      · intro empty
        apply recov.2.2.2.2
        simp [nonempty] at empty
        simp [next,nonempty,IouAmount.pop,empty.1,empty.2]
    · exact ⟨rfl,p,u,by omega,fun h => h⟩

theorem paid (p : 0 < v.q) (u : v.g.digits < 10^16) :
    value (v.q-(nonempty v.g).toNat) v.e * 10^16 ≤ exactGap v := by
  unfold exactGap value
  rw [Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  cases h : nonempty v.g
  · simp [nonempty] at h
    simp [h.2]
  · simp only [Bool.toNat_true]; omega

end XRPL.PoolDecimalRecovery
