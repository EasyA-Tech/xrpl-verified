import IouAmountGrow
import IouAmountAdjust

namespace XRPL.IouAmountSum
open IouAmount IouAmountOrder IouAmountLaw IouAmountScale IouAmountGrow

variable {c : Config} {x y z : Amount}

theorem lifted (h : Normal x) (n : x.mantissa ≠ 0) (c : Config) :
    let a := liftAmount c x
    10^depth c ≤ a.mantissa.natAbs ∧ a.mantissa.natAbs < 10^(depth c+1) ∧
    -99 ≤ a.exponent ∧ a.exponent ≤ 80 ∧
    decide (a.mantissa < 0) = decide (x.mantissa < 0) := by
  have f := normalized h n
  dsimp only [liftAmount]
  by_cases b : c.scale = .small <;> simp [depth,b,Int.natAbs_mul] <;> omega

theorem lifted_same (c : Config) :
    (liftAmount c x).mantissa.natAbs = (liftAmount c y).mantissa.natAbs ↔
    x.mantissa.natAbs = y.mantissa.natAbs := by
  by_cases b : c.scale = .small <;> simp [liftAmount,depth,b,Int.natAbs_mul] <;> omega

theorem sum_sign (a : Normal x) (b : Normal y) :
    lt x (neg y) = lt y (neg x) := by
  apply Bool.eq_iff_iff.mpr
  rw [lt_iff a (neg_normal b),lt_iff b (neg_normal a),units_neg,units_neg]
  omega

theorem not_opposite (ny : y.mantissa ≠ 0) (op : x ≠ neg y)
    (s : decide (x.mantissa < 0) ≠ decide (y.mantissa < 0)) (e : x.exponent = y.exponent) :
    x.mantissa.natAbs ≠ y.mantissa.natAbs := by
  intro h
  have p : x.mantissa = -y.mantissa := by
    by_cases a : x.mantissa < 0 <;> by_cases b : y.mantissa < 0 <;>
      simp [a,b] at s <;> omega
  apply op
  rw [neg,if_neg ny,← p,←e]

theorem recovery (a : Normal x) (b : Normal y) (nx : x.mantissa ≠ 0)
    (ny : y.mantissa ≠ 0) (op : x ≠ neg y)
    (s : decide (x.mantissa < 0) ≠ decide (y.mantissa < 0))
    (e : y.exponent ≤ x.exponent) (c : Config) (t : Nat) :
    let q := diff (align c (liftAmount c x) (liftAmount c y))
    grow c (24+t) q = grow c 24 q := by
  apply more_closed
  apply aligned_done _ _ _ (lifted a nx c).1 (lifted b ny c).2.1
  · intro v w
    apply not_opposite ny op s _ ((lifted_same c).mp w)
    simp [liftAmount] at v
    exact v
  · simp [liftAmount,e]

theorem aligned_bounds (a : Normal x) (b : Normal y) (nx : x.mantissa ≠ 0)
    (ny : y.mantissa ≠ 0) (c : Config) :
    let t := align c (liftAmount c x) (liftAmount c y)
    t.big + t.small < 2^128 ∧ t.g.digits < 10^16 ∧ -102 ≤ t.e ∧ t.e ≤ 80 := by
  let l := liftAmount c x
  let r := liftAmount c y
  let d := (l.exponent - r.exponent).toNat
  let v := if corrected c then min 3 (d - trim d r.mantissa.natAbs) else 0
  have lo : v ≤ 3 := by unfold v; split <;> omega
  have hi := Nat.pow_le_pow_right (n := 10) (by decide) lo
  have hl := lifted a nx c
  have hr := lifted b ny c
  have p : 10^(depth c+1) ≤ 10^19 := by unfold depth; split <;> decide
  have k := Nat.mul_le_mul (Nat.le_of_lt hl.2.1) hi
  have m := Nat.mul_le_mul_right (10^3) p
  have q := Nat.div_le_self r.mantissa.natAbs (10^(d-v))
  refine ⟨?_,IouAmountRound.digits_bound (Nat.mod_lt _ (Nat.pow_pos (by decide))) false,?_⟩
  · change l.mantissa.natAbs*10^v + r.mantissa.natAbs / 10^(d-v) < 2^128
    unfold l r at *
    omega
  · change -102 ≤ l.exponent - v ∧ l.exponent - v ≤ 80
    unfold l at *
    omega

theorem align_eq (e : x.exponent = y.exponent) (c : Config) :
    align c x y = ⟨x.mantissa.natAbs,y.mantissa.natAbs,x.exponent,⟨0,false⟩,
      corrected c && decide ((x.mantissa.natAbs < y.mantissa.natAbs ∧ x.mantissa < 0) ∨
        (y.mantissa.natAbs < x.mantissa.natAbs ∧ y.mantissa < 0))⟩ := by
  have t : (if corrected c then min 3 (0 - trim 0 y.mantissa.natAbs) else 0) = 0 := by simp
  simp [align,e,t,IouAmount.guard,Nat.mod_one]
  by_cases h : x.mantissa.natAbs < y.mantissa.natAbs
  · simp [h,Nat.not_lt.mpr (Nat.le_of_lt h)]
  · simp [h]

theorem numbers_swap (e : x.exponent = y.exponent)
    (ne : decide (x.mantissa < 0) ≠ decide (y.mantissa < 0) →
      x.mantissa.natAbs ≠ y.mantissa.natAbs) (c : Config) :
    addNumbers c x y = addNumbers c y x := by
  unfold addNumbers
  simp only [align_eq e c,align_eq e.symm c,e,or_comm,Nat.add_comm]
  by_cases eq : decide (x.mantissa < 0) = decide (y.mantissa < 0)
  · simp only [eq,if_true]
  · have rev := Ne.symm eq
    have m := ne eq
    rcases Nat.lt_or_gt_of_ne m with a|a
    · simp only [if_neg eq,if_neg rev,if_pos a,if_neg (Nat.not_lt.mpr (Nat.le_of_lt a))]
    · simp only [if_neg eq,if_neg rev,if_pos a,if_neg (Nat.not_lt.mpr (Nat.le_of_lt a))]

theorem add_comm (h : Normal x) (k : Normal y) (c : Config) :
    add c x y = add c y x := by
  by_cases nx : x = zero
  · rw [nx,add_right,add_left]
  by_cases ny : y = zero
  · rw [ny,add_right,add_left]
  have ax : x.mantissa ≠ 0 := by rcases h with h|h; exact (nx h).elim; omega
  have ay : y.mantissa ≠ 0 := by rcases k with k|k; exact (ny k).elim; omega
  have op : x = neg y ↔ y = neg x := by
    constructor
    · intro e; rw [e,neg_invol k]
    · intro e; rw [e,neg_invol h]
  by_cases a : x = neg y
  · simp only [add,if_neg nx,if_neg ny,if_neg ax,if_neg ay,if_pos a,if_pos (op.mp a)]
  simp only [add,if_neg nx,if_neg ny,if_neg ax,if_neg ay,if_neg a,
    if_neg (mt op.mpr a),sum_sign h k]
  rcases Int.lt_trichotomy (liftAmount c x).exponent (liftAmount c y).exponent with e|e|e
  · rw [if_pos e,if_neg (Int.not_lt.mpr (Int.le_of_lt e))]
  · have q := numbers_swap e (by
      intro s ab
      rw [(lifted h ax c).2.2.2.2,(lifted k ay c).2.2.2.2] at s
      apply not_opposite ay a s _ ((lifted_same c).mp ab)
      simp [liftAmount] at e
      exact e) c
    simp only [e,Int.lt_irrefl,if_false,q]
  · rw [if_neg (Int.not_lt.mpr (Int.le_of_lt e)),if_pos e]

end XRPL.IouAmountSum
