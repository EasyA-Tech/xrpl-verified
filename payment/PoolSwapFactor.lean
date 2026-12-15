import PoolSwapFee

namespace XRPL.PoolSwapFactor
open PoolSwap PoolSwapTrace PoolSwapFee
open PoolSwapExact (weight scale)
open IouAmount (Scale Config align addNumbers grow nonempty pop increment recover corrected depth cap)
open IouAmountFit (increment_exact floor_bounds)

variable {s : Scale} {k t n : Nat}

theorem trim_tens (n d : Nat) : IouAmount.trim d (n*10^d) = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,IouAmount.trim,Nat.mul_mod_left,if_pos rfl,
      Nat.mul_div_cancel _ (by decide),ih]

theorem one (s : Scale) :
    PoolSwap.cast ⟨s,.down⟩ (integral 1) = embed (10^digits s) (-(digits s : Int)) := by
  cases s <;> decide +kernel

theorem fee_shape (l : k ≤ 3) (t : Nat) (s : Scale) :
    lift (digits s) t k (-5) =
      embed (t*10^(digits s-5)*10^(5-k)) (-(digits s:Int) - (↑(5-k):Int)) := by
  have a := low s
  rw [lift, Nat.mul_assoc t,←Nat.pow_add,show digits s-5+(5-k) = digits s-k by omega]
  congr 1
  omega

theorem aligned (d m n : Nat) (e : Int) (p : 0 < d) (a : 0 < m) (c : Config) :
    align c (embed n e) (negate (embed (m*10^d) (e-d))) =
      ⟨n,m,e,⟨0,false⟩,true⟩ := by
  have b : 0 < m*10^d := Nat.mul_pos a (Nat.pow_pos (by decide))
  have eq : (e-(e-d)).toNat = d := by omega
  have neg : -(↑(m*10^d):Int) < 0 := by omega
  simp only [align,embed,negate,Int.natAbs_neg,show ∀ n : Nat, (n:Int).natAbs = n by intro n; rfl,
    eq,trim_tens,Nat.sub_self,Nat.min_zero,ite_self,Nat.sub_zero,Nat.pow_zero,Nat.mul_one,
    Nat.mul_div_cancel m (Nat.pow_pos (a := 10) (n := d) (by decide)),Nat.mul_mod_left,p,if_true,neg,decide_true]
  simp [IouAmount.guard]

theorem size (p : 0 < t) (h : t ≤ 1000) (s : Scale) :
    let n := weight t * 10^(digits s-5)
    n < 10^digits s ∧ 10^digits s ≤ n*10 ∧ n*10 < 10^(digits s+1) ∧
      (digits s = 18 → cap < n*10) := by
  rcases cases_digits s with a|a <;>
    simp only [a,weight,scale,cap] <;> omega

theorem recover_empty (p : 0 < t) (h : t ≤ 1000) (s : Scale) (e : Int) :
    let n := weight t * 10^(digits s-5)
    let c : Config := ⟨s,.down⟩
    let v := grow c 24 ⟨n,e,⟨0,false⟩⟩
    (recover (10^digits s) v.q v.e = (n*10,e-1)) ∧ v.g = ⟨0,false⟩ := by
  have k := size p h s
  let n := weight t * 10^(digits s-5)
  let c : Config := ⟨s,.down⟩
  let a : IouAmount.Slot := ⟨n,e,⟨0,false⟩⟩
  have z : IouAmountGrow.next a = ⟨n*10,e-1,⟨0,false⟩⟩ := by simp [a,IouAmountGrow.next,pop]
  have g : IouAmountGrow.more c (IouAmountGrow.next a) = false := by
    rw [z]
    have r : 10^depth c ≤ n*10 := k.2.1
    simp [IouAmountGrow.more,nonempty,Nat.not_lt.mpr r]
  have eq : grow c 24 a = if IouAmountGrow.more c a then IouAmountGrow.next a else a := by
    rw [IouAmountGrow.step,IouAmountGrow.step,if_neg (Bool.not_eq_true _ |>.mpr g)]
  dsimp only
  rw [eq]
  split
  · rw [z]
    simp [recover,show ¬ n*10 < 10^digits s from Nat.not_lt.mpr k.2.1]
    rfl
  · exact ⟨if_pos k.1,rfl⟩

theorem subtract (s : Scale) (e d m : Nat) (b : 0 < d) (a : 0 < m)
    (u : m < 10^e) (h : t ≤ 1000) (p : 0 < t)
    (diff : 10^e-m = weight t * 10^(digits s-5)) :
    let z := weight t * 10^(digits s-5)
    minus ⟨s,.down⟩ (embed (10^e) (-(e:Int)))
      (embed (m*10^d) (-(e:Int)-d)) = embed (z*10) (-(e:Int)-1) := by
  let f := embed (10^e) (-(e:Int))
  let g := embed (m*10^d) (-(e:Int)-d)
  let c : Config := ⟨s,.down⟩
  have i : 0 < f.mantissa := Int.ofNat_pos.mpr (Nat.pow_pos (by decide))
  have j : 0 < g.mantissa := Int.ofNat_pos.mpr (Nat.mul_pos a (Nat.pow_pos (by decide)))
  have k : g.exponent < f.exponent := by dsimp [f,g,embed]; omega
  have o : f ≠ negate (negate g) := by
    intro bad
    have v := congrArg StepNear.Amount.exponent bad
    change f.exponent = g.exponent at v
    omega
  have comp : IouAmount.lt f (negate (negate g)) = false := by
    have v : negate (negate g) = g := by simp [negate]
    rw [v]; simp [IouAmount.lt,Int.not_lt.mpr (Int.le_of_lt i),Int.not_lt.mpr (Int.le_of_lt j),
      Int.ne_of_gt i,Int.ne_of_gt j,k]
  have eq : align c f (negate g) = ⟨10^e,m,-(e:Int),⟨0,false⟩,true⟩ := aligned d m (10^e) _ b a c
  have ln : (negate g).mantissa < 0 := by simp [negate,j]
  have same : decide (f.mantissa < 0) ≠ decide ((negate g).mantissa < 0) := by
    simp [ln,Int.not_lt.mpr (Int.le_of_lt i)]
  have v : (negate g).exponent < f.exponent := k
  change plus c f (negate g) = embed _ _
  simp only [plus,if_neg (Int.ne_of_lt ln),if_neg (Int.ne_of_gt i),if_neg o,
    if_neg (Int.not_lt.mpr (Int.le_of_lt v)),comp,addNumbers,if_neg same,eq,
    if_pos u,Nat.sub_eq_zero_of_le (Nat.le_of_lt u),Nat.add_zero,diff]
  have law := recover_empty p h s (-(e:Int))
  have range := size p h s
  dsimp only [c]
  simp only [law.2,nonempty,bne_self_eq_false,Bool.or_self,increment_exact,ite_self,
    Bool.and_false,Bool.false_eq_true,if_false,Bool.toNat_false,Nat.sub_zero,depth_eq,
    law.1,Int.not_lt.mpr (Int.le_of_lt i),decide_false]
  rw [PoolSwapFee.exact c range.2.1 range.2.2.1 (Nat.mul_mod_left _ _) _]
  rfl


theorem log_size (p : 0 < t) (h : t ≤ 1000) : IouAmount.floorLog t ≤ 3 := by
  have q := (floor_bounds p).1
  by_cases ok : IouAmount.floorLog t ≤ 3
  · exact ok
  · have big := Nat.pow_le_pow_right (by decide : 10 > 0) (show 4 ≤ IouAmount.floorLog t by omega)
    omega

theorem factor_eq (p : 0 < t) (h : t ≤ 1000) (s : Scale) :
    factor s t = embed (weight t * 10^(digits s-5)*10) (-(digits s:Int)-1) := by
  have lim := log_size p h
  obtain ⟨lo,hi⟩ := floor_bounds p
  rw [factor,one,fee_eq lo hi lim s,fee_shape lim]
  apply subtract s (digits s) (5-IouAmount.floorLog t) (t*10^(digits s-5)) (by omega)
    (Nat.mul_pos p (Nat.pow_pos (by decide))) _ h p
  · rcases cases_digits s with a|a <;> rw [a] <;> unfold weight scale <;> omega
  · rcases cases_digits s with a|a <;> rw [a] <;> omega

theorem factor_zero (s : Scale) :
    fee s 0 = ⟨0,-2147483648⟩ ∧ factor s 0 = embed (10^digits s) (-(digits s:Int)) := by
  cases s <;> decide +kernel

theorem units_factor (s : Scale) (h : t ≤ 1000) :
    units (factor s t) * scale = grid * weight t := by
  by_cases z : t = 0
  · subst t
    cases s <;> decide +kernel
  rw [factor_eq (by omega) h,Nat.mul_comm grid]
  rcases cases_digits s with a|a <;> rw [a] <;>
    simp only [units,embed,show ∀ n : Nat, (n:Int).toNat = n by intro n; rfl,Nat.mul_assoc] <;>
    congr 1 <;> decide +kernel

theorem fee_ok (s : Scale) (h : t ≤ 1000) : feeOK s t = true :=
  decide_eq_true (Nat.le_of_eq (units_factor s h))

end XRPL.PoolSwapFactor
