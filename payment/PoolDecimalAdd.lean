import PoolDecimalDown

namespace XRPL.PoolDecimalAdd
open IouAmount (Scale Slot Aligned align number roundWide drop depth corrected addNumbers)
open PoolSwapTrace (units)
open PoolSwap (wrap plus)
open PoolDecimalDown

variable {s : Scale} {x y : IouAmount.Amount}

def both (a : Aligned) : Slot := ⟨a.big + a.small,a.e,a.g⟩

theorem ordered (s : Scale) (p : 0 ≤ x.mantissa) (q : 0 ≤ y.mantissa)
    (ord : y.exponent ≤ x.exponent) (lo : -236 ≤ y.exponent) :
    let a := align ⟨s,.down⟩ x y
    slot (both a) ≤ units x + units y ∧ -236 ≤ a.e ∧ a.signGuard = false := by
  let t := (x.exponent - y.exponent).toNat
  let d := if corrected ⟨s,.down⟩ then min 3 (t - IouAmount.trim t y.mantissa.natAbs) else 0
  have dt : d ≤ t := by unfold d; split <;> omega
  have e : x.exponent - d = y.exponent + ((t-d:Nat):Int) := by unfold t at *; omega
  have l : -236 ≤ x.exponent - d := by omega
  refine ⟨?_,l,?_⟩
  · change value (x.mantissa.natAbs * 10^d + y.mantissa.natAbs / 10^(t-d))
      (x.exponent - d) ≤ value x.mantissa.toNat x.exponent + value y.mantissa.toNat y.exponent
    rw [show x.mantissa.toNat = x.mantissa.natAbs by omega,
      show y.mantissa.toNat = y.mantissa.natAbs by omega]
    unfold value
    rw [Nat.add_mul]
    apply Nat.add_le_add
    · exact Nat.le_of_eq (expand _ _ (by omega))
    · rw [e]
      exact shrink _ _ (by omega)
  · simp [align,Int.not_lt.mpr p,Int.not_lt.mpr q]

theorem narrowed (s : Scale) (a : Slot) (lo : -236 ≤ a.e) :
    let b := if a.q ≥ 10^(depth ⟨s,.down⟩ + 1) || a.q > IouAmount.cap then drop a else a
    let v := roundWide ⟨s,.down⟩ false b
    pair (number ⟨s,.down⟩ false v.1 v.2 false) ≤ slot a := by
  let b := if a.q ≥ 10^(depth ⟨s,.down⟩ + 1) || a.q > IouAmount.cap then drop a else a
  have aux : slot b ≤ slot a ∧ a.e ≤ b.e := by
    unfold b
    split
    · exact ⟨reduce (by omega),by simp [drop]; omega⟩
    · exact ⟨Nat.le_refl _,Int.le_refl _⟩
  have w := wide s (a := b) (by omega)
  have h : -237 ≤ (roundWide ⟨s,.down⟩ false b).2 := by omega
  exact Nat.le_trans (normalized _ _ h s) (Nat.le_trans w.1 aux.1)

theorem sum (s : Scale) (p : 0 ≤ x.mantissa) (q : 0 ≤ y.mantissa)
    (ord : y.exponent ≤ x.exponent) (lo : -236 ≤ y.exponent) :
    pair (addNumbers ⟨s,.down⟩ x y) ≤ units x + units y := by
  have ⟨v,l,g⟩ := ordered s p q ord lo
  simp only [addNumbers,Int.not_lt.mpr p,Int.not_lt.mpr q,decide_false,if_true,g]
  apply Nat.le_trans _ v
  split
  · exact normalized _ _ (by omega) s
  · exact narrowed s (both (align ⟨s,.down⟩ x y)) l

theorem sign (v : Nat × Int) (b : Bool) : units (wrap v b) ≤ pair v := by
  cases b <;> simp [units,wrap,pair,value,IouAmount.signed]

theorem plus_bound (s : Scale) (p : 0 ≤ x.mantissa) (q : 0 ≤ y.mantissa)
    (l : -236 ≤ x.exponent) (r : -236 ≤ y.exponent) :
    units (plus ⟨s,.down⟩ x y) ≤ units x + units y := by
  rw [plus]
  split
  · exact Nat.le_add_right _ _
  split
  · exact Nat.le_add_left _ _
  split
  · simp [units]
  apply Nat.le_trans (sign _ _)
  split
  · rw [Nat.add_comm]; exact sum s q p (by omega) l
  · exact sum s p q (by omega) r

end XRPL.PoolDecimalAdd
