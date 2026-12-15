import PoolSwapIntegral

namespace XRPL.PoolDecimalDown
open IouAmount (Scale Slot fit number roundWide drop recover increment depth corrected)
open PoolSwapFee (digits high)
open PoolSwapTrace (units)

def value (q : Nat) (e : Int) := q * 10^(e + 256).toNat
def pair (p : Nat × Int) := value p.1 p.2
def slot (a : Slot) := value a.q a.e

variable {s : Scale} {e : Int} {a : Slot}

theorem expand (q d : Nat) (h : -256 ≤ e - (d:Int)) :
    value (q*10^d) (e-d) = value q e := by
  unfold value
  rw [Nat.mul_assoc,←Nat.pow_add,show d + (e-d+256).toNat = (e+256).toNat by omega]

theorem shrink (q d : Nat) (h : -256 ≤ e) :
    value (q/10^d) (e+d) ≤ value q e := by
  unfold value
  rw [show (e+(d:Int)+256).toNat = d+(e+256).toNat by omega,
    Nat.pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem reduce (h : -256 ≤ a.e) : slot (drop a) ≤ slot a :=
  shrink a.q 1 h

theorem trim (p : Nat) (h : -256 ≤ a.e) :
    let b := if a.q > p then drop a else a
    slot b ≤ slot a ∧ a.e ≤ b.e := by
  dsimp only
  split
  · exact ⟨reduce h,by simp [drop]; omega⟩
  · exact ⟨Nat.le_refl _,Int.le_refl _⟩

theorem fit_down (q : Nat) (sticky : Bool) (h : -237 ≤ e) (s : Scale) :
    let a := fit (digits s) q e sticky
    slot a ≤ value q e ∧ -255 ≤ a.e := by
  have l := high s
  let g := digits s - IouAmount.floorLog q
  have lo : -255 ≤ e - g := by unfold g; omega
  have u : -256 ≤ e - g := by omega
  exact ⟨Nat.le_trans (shrink _ _ u) (Nat.le_of_eq (expand q g u)),by
    simp only [fit]; omega⟩

theorem restore (p q : Nat) (h : -255 ≤ e) :
    pair (recover p q e) = value q e ∧ e - 1 ≤ (recover p q e).2 := by
  unfold recover
  split
  · exact ⟨expand q 1 (by omega), Int.le_refl _⟩
  · exact ⟨rfl,by simp; omega⟩

theorem wide (s : Scale) (h : -255 ≤ a.e) :
    pair (roundWide ⟨s,.down⟩ false a) ≤ slot a ∧
    a.e - 1 ≤ (roundWide ⟨s,.down⟩ false a).2 := by
  simp only [roundWide,increment,Bool.false_and,Bool.not_false,if_true]
  split
  next bound =>
    have lo : IouAmount.cap ≤ a.q := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
      exact bound.1.2
    exact ⟨Nat.mul_le_mul_right _ lo,by simp; omega⟩
  · exact ⟨Nat.le_of_eq (restore _ _ h).1,(restore _ _ h).2⟩

theorem normalized (q : Nat) (sticky : Bool) (h : -237 ≤ e) (s : Scale) :
    pair (number ⟨s,.down⟩ false q e sticky) ≤ value q e := by
  rw [number]
  split
  · simp [pair,value]
  · have z := fit_down q sticky h s
    have j := trim (if corrected ⟨s,.down⟩ then IouAmount.cap+3 else IouAmount.cap)
      (a := fit (digits s) q e sticky) (by have := z.2; omega)
    exact Nat.le_trans (wide s (Int.le_trans z.2 j.2)).1 (Nat.le_trans j.1 z.1)

end XRPL.PoolDecimalDown
