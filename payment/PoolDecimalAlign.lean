import PoolDecimalRecovery
import PoolDecimalGap

namespace XRPL.PoolDecimalAlign
open PoolSwap (Amount negate)
open PoolSwapTrace (units)
open IouAmount (align Scale corrected nonempty)
open PoolDecimalRecovery (exactGap)
open PoolDecimalDown (expand value)
open IouAmountGrow (diff)

variable {e f : Int} {n m k : Nat} {x y : Amount}

theorem fraction (n : Nat) (h : k ≤ 16) :
    let d := 10^k
    let g := IouAmount.guard (n%d) d
    (n/d*10^16+g.digits)*d = n*10^16 := by
  dsimp only [IouAmount.guard]
  let d := 10^k
  have dvd : d ∣ n%d*10^16 := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 h) _
  have eq := Nat.div_mul_cancel dvd
  have dec := Nat.div_add_mod n d
  rw [Nat.mul_comm] at dec
  rw [Nat.add_mul,eq,Nat.mul_right_comm (n/d),←Nat.add_mul,dec]

theorem aligned (ord : f ≤ e) (lo : -18 ≤ e) (sep : (e-f).toNat ≤ 16)
    (d : k ≤ (e-f).toNat) (lt : m/10^((e-f).toNat-k) < n*10^k) :
    let w := 10^((e-f).toNat-k)
    let g := IouAmount.guard (m%w) w
    value ((n*10^k-m/w)*10^16-g.digits) (e-k) + value m f * 10^16 =
      value n e * 10^16 := by
  let i := (e-f).toNat-k
  let w := 10^i
  let g := IouAmount.guard (m%w) w
  have h := fraction m (show i ≤ 16 by unfold i; omega)
  have z : g.digits < 10^16 := IouAmountRound.digits_bound
    (Nat.mod_lt m (show 0 < w by exact Nat.pow_pos (by decide))) false
  have eq : value m f * 10^16 = value (m/w*10^16 + g.digits) (e-k) := by
    have exp : (e-k+256).toNat = i+(f+256).toNat := by unfold i; omega
    unfold value
    rw [exp,Nat.pow_add,←Nat.mul_assoc,h,Nat.mul_right_comm m]
  have l : -256 ≤ e-k := by omega
  dsimp only
  rw [eq,←expand n k l]
  unfold value
  rw [Nat.mul_right_comm (n*10^k),←Nat.add_mul]
  apply congrArg (· * 10^(e-k+256).toNat)
  change (n*10^k-m/w)*10^16-g.digits + (m/w*10^16+g.digits) = n*10^k*10^16
  change m/w < n*10^k at lt
  omega

theorem order (s : Scale) (p : 10^18 ≤ x.mantissa.toNat) (q : 0 < y.mantissa)
    (hi : y.mantissa.natAbs < 10^19) (ord : y.exponent ≤ x.exponent)
    (lt : x.exponent = y.exponent → y.mantissa < x.mantissa)
    (l : -18 ≤ x.exponent) (sep : (x.exponent-y.exponent).toNat ≤ 16) :
    let a := align ⟨s,.down⟩ x (negate y)
    a.small < a.big ∧ -21 ≤ a.e ∧ a.g.digits < 10^16 ∧
      (a.signGuard = true ∨ nonempty a.g = false) ∧
      exactGap (diff a) + units y * 10^16 = units x * 10^16 := by
  let t := (x.exponent-y.exponent).toNat
  let k := if corrected ⟨s,.down⟩ then min 3 (t - IouAmount.trim t y.mantissa.natAbs) else 0
  let w := 10^(t-k)
  have le : k ≤ t := by unfold k; split <;> omega
  have cap : k ≤ 3 := by unfold k; split <;> omega
  have cmp : y.mantissa.natAbs / w < x.mantissa.natAbs * 10^k := by
    rw [Nat.div_lt_iff_lt_mul (show 0 < w by exact Nat.pow_pos (by decide)),Nat.mul_assoc]
    unfold w
    rw [←Nat.pow_add,Nat.add_sub_of_le le]
    by_cases zero : t = 0
    · rw [zero,Nat.pow_zero,Nat.mul_one]
      have := lt (by unfold t at zero; omega)
      omega
    · have z := Nat.pow_le_pow_right (n := 10) (by decide) (show 1 ≤ t by omega)
      have := Nat.mul_le_mul (show 10^18 ≤ x.mantissa.natAbs by omega) z
      omega
  let a := align ⟨s,.down⟩ x (negate y)
  have j : a.small < a.big := by
    simp only [a,align,negate,Int.natAbs_neg]
    exact cmp
  refine ⟨j,?_,?_,?_,?_⟩
  · change -21 ≤ a.e
    simp only [a,align,negate,Int.natAbs_neg]
    change -21 ≤ x.exponent-k
    omega
  · exact IouAmountRound.digits_bound (Nat.mod_lt _ (Nat.pow_pos (by decide))) false
  · by_cases z : t = 0
    · right
      simp only [align,negate,Int.natAbs_neg]
      change nonempty (IouAmount.guard (y.mantissa.natAbs%w) w) = false
      simp [w,z,nonempty,IouAmount.guard] <;> omega
    · left
      have u : 0 < (x.exponent-y.exponent).toNat := by unfold t at z; omega
      simp [align,negate,u,q]
  · change exactGap (diff a) + units y * 10^16 = units x * 10^16
    rw [diff,exactGap]
    simp only [Nat.sub_eq_zero_of_le (Nat.le_of_lt j),Nat.add_zero]
    simp only [a,align,negate,Int.natAbs_neg,
      units,show x.mantissa.toNat = x.mantissa.natAbs by omega,
      show y.mantissa.toNat = y.mantissa.natAbs by omega]
    exact aligned ord l sep le cmp

end XRPL.PoolDecimalAlign
