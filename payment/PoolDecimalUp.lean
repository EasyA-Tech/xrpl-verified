import PoolDecimalDown

namespace XRPL.PoolDecimalUp
open IouAmount (Scale Slot fit number roundWide drop increment depth corrected nonempty cap)
open PoolSwapFee (digits high)
open PoolDecimalDown

def Modern (s : Scale) := s = .large320 ∨ s = .large330
def top (a : Slot) := value (a.q + (nonempty a.g).toNat) a.e

variable {s : Scale} {e : Int} {a : Slot}

theorem next_digit (q d : Nat) (h : -256 ≤ e) :
    value (q+1) e ≤ value (q/10^d+1) (e+d) := by
  unfold value
  rw [show (e+(d:Int)+256).toNat = d+(e+256).toNat by omega,
    Nat.pow_add,←Nat.mul_assoc]
  have u := Nat.div_add_mod q (10^d)
  rw [Nat.mul_comm] at u
  have v := Nat.mod_lt q (show 0 < 10^d from Nat.pow_pos (by decide))
  apply Nat.mul_le_mul_right
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem moved (g : IouAmount.Guard) (d : Nat) :
    nonempty (IouAmount.push g d) = false → nonempty g = false ∧ d = 0 := by
  intro h
  simp [IouAmount.push,nonempty] at h
  simp [nonempty]
  exact ⟨⟨h.1.1,by omega⟩,by omega⟩

theorem dropped (h : -256 ≤ a.e) : top a ≤ top (drop a) := by
  unfold top drop
  dsimp only
  cases z : nonempty (IouAmount.push a.g (a.q%10))
  · obtain ⟨g,d⟩ := moved _ _ z
    have eq : a.q / 10 * 10 = a.q := by omega
    simp only [g,Bool.toNat_false,Nat.add_zero]
    have t := expand (e := a.e+1) (a.q / 10) 1 (by omega)
    rw [show (10:Nat)^1 = 10 by decide,eq,show a.e+1-(↑(1:Nat):Int) = a.e by omega] at t
    exact Nat.le_of_eq t
  · apply Nat.le_trans _ (next_digit a.q 1 h)
    exact Nat.mul_le_mul_right _ (by cases nonempty a.g <;> simp)

theorem corrected_top (lo : cap ≤ a.q) (hi : a.q < cap + 3) :
    let mid := if a.q % 10 < 9 && nonempty a.g then a.q+1 else a.q
    let g := IouAmount.push a.g ((mid-cap)*10 / 3)
    top a ≤ value (if nonempty g then cap+3 else cap) a.e := by
  dsimp only
  apply Nat.mul_le_mul_right
  generalize hg : nonempty (IouAmount.push a.g (((if a.q % 10 < 9 && nonempty a.g then a.q+1 else a.q)-cap)*10 / 3)) = flag
  cases flag
  case true => cases nonempty a.g <;> simp only [if_true,Bool.toNat_true,Bool.toNat_false] <;> omega
  case false =>
    obtain ⟨g,d⟩ := moved _ _ hg
    simp [g] at d ⊢
    omega
theorem wide_up (m : Modern s) (h : -255 ≤ a.e) :
    top a ≤ pair (roundWide ⟨s,.up⟩ false a) := by
  have mode : (decide (s = Scale.legacy) || decide (s = Scale.small)) = false := by
    rcases m with rfl|rfl <;> decide
  simp only [roundWide,increment,Bool.not_false,Bool.true_and,
    show (IouAmount.Mode.up != .nearest) = true by decide,Bool.true_or,Bool.and_true,mode]
  split
  next b =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at b
    exact corrected_top b.1.2 b.2
  split
  next g =>
    simp only [Bool.not_eq_true'] at g
    rw [(restore _ _ h).1,top,g]; exact Nat.le_refl _
  next g =>
    have z : nonempty a.g = true := by simpa using g
    split
    · rw [(restore _ _ h).1,top,z]; exact Nat.le_refl _
    · simp only [Bool.false_eq_true,if_false]
      rw [(restore _ _ (show -255 ≤ (drop a).e by simp [drop]; omega)).1]
      exact dropped (by omega)

end XRPL.PoolDecimalUp
