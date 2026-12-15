import IouAmountOrder

namespace XRPL.IouAmountLaw
open IouAmount IouAmountFit IouAmountOrder

variable {x y z : Amount} {c : Config} {n d : Nat} {up : Bool}

theorem make_id (h : Normal x) (c : Config) : make c x.mantissa x.exponent = .ok x := by
  rcases h with h|⟨l,u,a,b⟩
  · subst x; rfl
  · exact make_exact l u a b c

theorem neg_normal (h : Normal x) : Normal (neg x) := by
  unfold neg
  split
  · exact .inl rfl
  · exact .inr (by simp only [Int.natAbs_neg]; exact normalized h (by assumption))

theorem neg_invol (h : Normal x) : neg (neg x) = x := by
  rcases h with h|⟨l,u,a,b⟩
  · subst x; rfl
  · simp [neg,show x.mantissa ≠ 0 by omega]

theorem units_neg (x : Amount) : units (neg x) = -(units x) := by
  by_cases h : x.mantissa = 0
  · simp [neg,units,h,zero,StepNear.zero]
  · simp [neg,units,h,Int.neg_mul]

theorem add_normal (a : Normal x) (b : Normal y) (h : add c x y = .ok z) : Normal z := by
  unfold add at h
  split at h
  · rwa [←Except.ok.inj h]
  split at h
  · rwa [←Except.ok.inj h]
  split at h
  · exact make_normal h
  split at h
  · exact make_normal h
  split at h
  · exact .inl (Except.ok.inj h).symm
  exact make_normal h

theorem sub_normal (a : Normal x) (b : Normal y) (h : sub c x y = .ok z) : Normal z :=
  add_normal a (neg_normal b) h

theorem add_right (c : Config) (x : Amount) : add c x zero = .ok x := by simp [add]

theorem add_left (c : Config) (x : Amount) : add c zero x = .ok x := by
  by_cases h : x = zero <;> simp [add,h]

theorem cancel (h : Normal x) (c : Config) : sub c x x = .ok zero := by
  by_cases a : x.mantissa = 0
  · rcases h with h|h
    · subst x; rfl
    · omega
  · have nz : x ≠ zero := by intro e; subst x; contradiction
    have v : (neg x).mantissa ≠ 0 := by simp [neg,a]
    have n : neg x ≠ zero := fun e => v (by rw [e]; rfl)
    simp [sub,add,neg_invol h,n,nz,a,v]

theorem min_normal : Normal minPositive := .inr (by decide)

theorem make_nonneg {m e : Int} (a : 0 ≤ m) (h : make c m e = .ok z) :
    0 ≤ z.mantissa := by
  by_cases t : m = 0
  · simp [t,make] at h; subst z; decide
  rw [make_pack c t] at h
  unfold pack at h
  split at h
  · contradiction
  split at h
  · rw [←Except.ok.inj h]; decide
  · rw [←Except.ok.inj h]; simp [signed,Int.not_lt.mpr a]

theorem adjust_normal {b : Bool} {r : Ratio} (a : Normal x)
    (h : adjust c b up r x = .ok z) : Normal z := by
  unfold adjust at h
  split at h
  · split at h
    · rw [←Except.ok.inj h]
      split
      · exact neg_normal min_normal
      · exact min_normal
    · exact make_normal h
  · rwa [←Except.ok.inj h]

theorem ratio_normal (h : mulRatio c x n d up = .ok z) : Normal z := by
  unfold mulRatio at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  · rename_i w hw; exact adjust_normal (make_normal hw) h

theorem ratio_nonneg (a : 0 ≤ x.mantissa) (h : mulRatio c x n d up = .ok z) :
    0 ≤ z.mantissa := by
  unfold mulRatio at h
  split at h
  · contradiction
  simp only [Int.not_lt.mpr a,decide_false] at h
  split at h
  · contradiction
  · rename_i w hw
    have wn := make_nonneg (by simp [signed]) hw
    unfold adjust at h
    split at h
    · split at h
      · rw [←Except.ok.inj h]; decide
      · exact make_nonneg (by simp [signed]; omega) h
    · rwa [←Except.ok.inj h]

theorem scaled_equal (h : Normal x) (p : 0 < d) :
    scaled x d d = ⟨x.mantissa.natAbs,x.exponent,false⟩ := by
  have le : x.mantissa.natAbs ≤ 10^18 := by have := StepNear.normal_bound h; unfold StepNear.Bounded at this; omega
  have k := Nat.sub_eq_zero_of_le (ceil_le le)
  simp [scaled,shrink,enlarge,Nat.mul_div_cancel _ p,k,Nat.mod_one]

theorem parity (c : Config) (h : Normal x) (p : 0 < d) (up : Bool) :
    mulRatio c x d d up = .ok x := by
  simp [mulRatio,Nat.ne_of_gt p,scaled_equal h p,signed_self,make_id h c,adjust]

theorem scaled_zero (e : Int) (d : Nat) : shrink (enlarge 0 d) e = ⟨0,e,false⟩ := by
  simp [shrink,enlarge,ceilLog,floorLog,scan]

theorem times_zero (c : Config) (x : Amount) (p : 0 < d) (up : Bool) :
    mulRatio c x 0 d up = .ok zero := by
  simp [mulRatio,scaled,Nat.ne_of_gt p,scaled_zero,signed,make,adjust]

theorem make_no_div {m e : Int} (c : Config) : make c m e ≠ .error .division := by
  unfold make
  split
  · simp
  unfold pack
  dsimp only
  split <;> simp <;> split <;> simp

theorem division_iff (x : Amount) (c : Config) (n d : Nat) (up : Bool) :
    mulRatio c x n d up = .error .division ↔ d = 0 := by
  by_cases p : d = 0
  · simp [p,mulRatio]
  simp only [mulRatio,p,if_false,iff_false]
  split
  · rename_i err he
    intro h
    cases h
    exact make_no_div c he
  · unfold adjust
    split
    · split
      · simp
      · exact make_no_div _
    · simp

theorem ratio_near (a : Normal y) (h : mulRatio c x n d up = .ok z) :
    StepNear.checkNear y z = StepNear.eval StepNear.binary y z :=
  StepNear.normalized a (ratio_normal h)

end XRPL.IouAmountLaw
