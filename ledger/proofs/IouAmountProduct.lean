import IouAmountLaw

/-! Exact representation through IOUAmount.cpp 93–190. The residual flag
describes the value before IOU normalization. -/
namespace XRPL.IouAmountProduct
open IouAmount IouAmountFit

variable {u d n : Nat} {x : Amount}

def divisor (p : Product) : Nat := 10^(ceilLog p.whole - 18)

def residual (p : Product) (d : Nat) : Nat := d * (p.whole % divisor p) + p.rest

theorem maxRep_floor : floorLog cap = 18 := floor_eq (by decide) (by decide)

theorem table (i : Nat) (p : i < 30) : 10^i < 2^128 := by
  have := Nat.pow_le_pow_right (n := 10) (by decide) (show i ≤ 29 by omega)
  omega

theorem product_bound (a : Normal x) (b : n < 2^32) : x.mantissa.natAbs * n ≤ 10^26 := by
  have h := StepNear.normal_bound a
  have := Nat.mul_le_mul (Nat.le_of_lt h.1) (Nat.le_of_lt b)
  omega

theorem grow_max (u d : Nat) : (enlarge u d).growBy ≤ 18 := by
  unfold enlarge
  dsimp
  split <;> omega

theorem low_max (a : u ≤ 10^26) (d : Nat) : u/d * 10^(enlarge u d).growBy ≤ 10^26 := by
  have q := Nat.div_le_self u d
  by_cases e : (enlarge u d).growBy = 0
  · rw [e,Nat.pow_zero,Nat.mul_one]; omega
  have b : ceilLog (u/d) + (enlarge u d).growBy = 18 := by
    unfold enlarge at *
    dsimp at *
    split at e <;> simp_all <;> omega
  have r := Nat.mul_le_mul_right (10^(enlarge u d).growBy) (ceil_bound (u/d))
  rw [←Nat.pow_add,b] at r
  omega

theorem rem_max (u : Nat) (p : 0 < d) (b : d < 2^32) :
    u%d * 10^(enlarge u d).growBy < 10^28 := by
  have h := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_trans (Nat.mod_lt u p) b))
    (Nat.pow_le_pow_right (n := 10) (by decide) (grow_max u d))
  omega

theorem whole_max (a : u ≤ 10^26) (p : 0 < d) :
    (enlarge u d).whole ≤ 10^27 := by
  let t := 10^(enlarge u d).growBy
  have k : u%d * t / d < t :=
    (Nat.div_lt_iff_lt_mul p).mpr (by
      rw [Nat.mul_comm t d]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt u p) (Nat.pow_pos (by decide)))
  have j : t ≤ 10^18 := Nat.pow_le_pow_right (by decide) (grow_max u d)
  have l : u/d*t ≤ 10^26 := low_max a d
  change u/d*t + u%d*t/d ≤ 10^27
  omega

theorem enlarge_eq (u d : Nat) :
    d * (enlarge u d).whole + (enlarge u d).rest = u * 10^(enlarge u d).growBy := by
  let t := 10^(enlarge u d).growBy
  change d * (u/d*t + u%d*t/d) + u%d*t%d = u*t
  rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod,← Nat.mul_assoc,←Nat.add_mul,Nat.div_add_mod]

theorem enlarge_rest (u : Nat) (h : 0 < d) : (enlarge u d).rest < d := Nat.mod_lt _ h

theorem shrink_cap (p : Product) (e : Int) : (shrink p e).mag ≤ 10^18 := by
  have a := ceil_bound p.whole
  have b := Nat.pow_le_pow_right (n := 10) (by decide)
    (show ceilLog p.whole ≤ 18 + (ceilLog p.whole - 18) by omega)
  rw [Nat.pow_add] at b
  rw [Nat.mul_comm] at b
  exact Nat.div_le_of_le_mul (Nat.le_trans a b)

theorem shrink_eq (p : Product) (e : Int) (d : Nat) :
    d * (shrink p e).mag * divisor p + residual p d = d * p.whole + p.rest := by
  change d * (p.whole / divisor p) * divisor p + (d * (p.whole % divisor p) + p.rest) = _
  rw [Nat.mul_assoc,←Nat.add_assoc,←Nat.mul_add,Nat.mul_comm (p.whole / divisor p),Nat.div_add_mod]

theorem residual_lt (p : Product) (a : p.rest < d) : residual p d < d * divisor p := by
  have k := Nat.mod_lt p.whole (show 0 < divisor p from Nat.pow_pos (by decide))
  have b := Nat.mul_le_mul_left d (show p.whole % divisor p + 1 ≤ divisor p by omega)
  rw [Nat.mul_succ] at b
  unfold residual
  omega

theorem has_rem (p : Product) (e : Int) (h : 0 < d) :
    (shrink p e).hasRem = true ↔ 0 < residual p d := by
  simp only [shrink,Bool.or_eq_true,bne_iff_ne,residual,divisor]
  by_cases a : p.whole % 10^(ceilLog p.whole - 18) = 0
  · rw [a,Nat.mul_zero]; omega
  · have := Nat.mul_pos h (Nat.pos_of_ne_zero a)
    omega

theorem accurate (x : Amount) (n : Nat) (hd : 0 < d) :
    let u := x.mantissa.natAbs * n
    let p := enlarge u d
    let r := scaled x n d
    r.exp = x.exponent - p.growBy + (↑(ceilLog p.whole - 18) : Int) ∧
    u * 10^p.growBy = d * r.mag * divisor p + residual p d ∧
    residual p d < d * divisor p ∧
    (r.hasRem = true ↔ 0 < residual p d) := by
  dsimp only [scaled]
  exact ⟨rfl,(enlarge_eq _ _).symm.trans (shrink_eq _ _ _).symm,
    residual_lt _ (enlarge_rest _ hd),has_rem _ _ hd⟩

theorem bounded (a : Normal x) (b : n < 2^32) (hd : 0 < d) (v : d < 2^32) :
    let u := x.mantissa.natAbs * n
    let p := enlarge u d
    let r := scaled x n d
    u < 2^96 ∧ ceilLog (u/d) < 30 ∧ p.growBy < 30 ∧
    (u/d)*10^p.growBy < 2^128 ∧ (u%d)*10^p.growBy < 2^128 ∧
    p.whole < 2^128 ∧ ceilLog p.whole < 30 ∧ ceilLog p.whole - 18 ≤ 9 ∧
    r.mag ≤ cap ∧ -118 ≤ r.exp ∧ r.exp ≤ 89 := by
  let u := x.mantissa.natAbs * n
  let p := enlarge u d
  have hu : u ≤ 10^26 := product_bound a b
  have hp : p.whole ≤ 10^27 := whole_max hu hd
  have hlo := low_max hu d
  have hre := rem_max u hd v
  have hg := grow_max u d
  have hq := ceil_le (Nat.le_trans (Nat.div_le_self u d) hu)
  have hw := ceil_le hp
  have hr := shrink_cap p x.exponent
  have bl := StepNear.normal_bound a
  have he := (accurate x n hd).1
  dsimp only [p,u,scaled,cap] at *
  unfold StepNear.Bounded at bl
  omega

end XRPL.IouAmountProduct
