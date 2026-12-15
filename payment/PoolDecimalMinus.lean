import PoolDecimalFinish

namespace XRPL.PoolDecimalMinus
open IouAmount (Scale align lt)
open PoolSwap (Amount negate minus plus wrap)
open PoolSwapTrace (units)
open PoolDecimalFinish (finish final)

variable {s : Scale} {x y : Amount}

theorem positive (p : 10^18 ≤ x.mantissa.toNat) (q : 0 < y.mantissa)
    (hi : y.mantissa.natAbs < 10^19) (l : -18 ≤ x.exponent)
    (sep : (x.exponent-y.exponent).toNat ≤ 16)
    (hit : 0 < (minus ⟨s,.down⟩ x y).mantissa) :
    units (minus ⟨s,.down⟩ x y) + units y ≤ units x ∧
    -256 ≤ (minus ⟨s,.down⟩ x y).exponent := by
  have px : 0 < x.mantissa := by omega
  have ny : (negate y).mantissa < 0 := by simp [negate,q]
  have nn : negate (negate y) = y := by cases y; simp [negate]
  have ne : x ≠ y := by
    intro eq
    rw [minus,plus,if_neg (Int.ne_of_lt ny),if_neg (Int.ne_of_gt px),nn,if_pos eq] at hit
    exact Int.lt_irrefl _ hit
  let cfg : IouAmount.Config := ⟨s,.down⟩
  let v := if x.exponent < (negate y).exponent then IouAmount.addNumbers cfg (negate y) x
    else IouAmount.addNumbers cfg x (negate y)
  have id : minus cfg x y = wrap v (lt x y) := by
    rw [minus,plus,if_neg (Int.ne_of_lt ny),if_neg (Int.ne_of_gt px),nn,if_neg ne]
  have ord : lt x y = false := by
    cases z : lt x y
    · rfl
    · rw [id,z] at hit
      simp [wrap,IouAmount.signed] at hit
      omega
  have cmp : y.exponent ≤ x.exponent ∧ (x.exponent = y.exponent → y.mantissa < x.mantissa) := by
    have nd : x.exponent = y.exponent → x.mantissa ≠ y.mantissa := by
      intro h eq
      exact ne (by cases x; cases y; congr)
    simp only [lt,show ¬ x.mantissa < 0 by omega,show ¬ y.mantissa < 0 by omega,
      Int.ne_of_gt px,Int.ne_of_gt q,decide_false,bne_self_eq_false,Bool.false_eq_true,
      if_false,Bool.not_false] at ord
    split at ord
    · constructor <;> omega
    split at ord
    · contradiction
    · simp only [decide_eq_false_iff_not] at ord
      constructor
      · omega
      · intro h; have := nd h; omega
  obtain ⟨small,low,u,g,sum⟩ := PoolDecimalAlign.order s p q hi cmp.1 cmp.2 l sep
  let a := align cfg x (negate y)
  have form : v = finish s a := by
    have z : ¬ x.exponent < (negate y).exponent := Int.not_lt.mpr cmp.1
    unfold v
    rw [if_neg z]
    change (align cfg x (negate y)).small < (align cfg x (negate y)).big at small
    simp only [IouAmount.addNumbers,show ¬ x.mantissa < 0 by omega,ny,decide_false,
      decide_true,Bool.false_eq_true,if_false,if_pos small]
    rfl
  have h := final s small low u g
  rw [id,ord,form] at hit ⊢
  have gt : 0 < (finish s a).1 := by
    change 0 < ((finish s a).1 : Int) at hit
    omega
  refine ⟨?_,h.2 gt⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 10^16 by decide)
  rw [Nat.add_mul,←sum]
  exact Nat.add_le_add_right h.1 _

end XRPL.PoolDecimalMinus
