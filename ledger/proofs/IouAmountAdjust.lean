import IouAmountProduct
import IouAmountScale

/-! The final unit correction after conversion to IOU precision, including
the minimum amount, decimal carry and signed overflow. -/
namespace XRPL.IouAmountAdjust
open IouAmount IouAmountLaw IouAmountFit IouAmountOrder

variable {x z : Amount} {c : Config} {b up : Bool} {r : Ratio}

def SameSign (b : Bool) (a : Amount) : Prop :=
  a = zero ∨ decide (a.mantissa < 0) = b

def successor (b : Bool) (x : Amount) : Except Error Amount :=
  if x = zero then .ok ⟨signed b (10^15),-96⟩
  else pack b (carry (x.mantissa.natAbs+1) x.exponent)

theorem signed_sign {q : Nat} (p : 0 < q) (b : Bool) :
    decide (signed b q < 0) = b := by cases b <;> simp [signed,p]

theorem make_sign (b : Bool) (q : Nat) (e : Int) (h : make c (signed b q) e = .ok z) :
    SameSign b z := by
  by_cases a : q = 0
  · simp [a,signed,make] at h; exact .inl h.symm
  have j := signed_abs b q
  have v : signed b q ≠ 0 := by omega
  have p := (candidate_bounds v e c).1
  rw [make_pack c v,signed_sign (Nat.pos_of_ne_zero a)] at h
  unfold pack at h
  split at h
  · contradiction
  split at h
  · exact .inl (Except.ok.inj h).symm
  · right
    rw [←Except.ok.inj h]
    exact signed_sign (by omega) b

theorem bump {q : Nat} (l : 10^15 ≤ q) (u : q < 10^16) (b : Bool) (e : Int) (c : Config) :
    make c (signed b (q+1)) e = pack b (carry (q+1) e) := by
  by_cases a : q+1 = 10^16
  · rw [a]
    have v : fit 15 (10^16) e false = ⟨10^15,e+1,⟨0,false⟩⟩ := by
      simpa only [Int.add_sub_cancel] using
        (IouAmountScale.fit_ten (n := 10^15) (by decide) 15 (e+1) false).trans
          (fit_exact (Nat.le_refl _) (by decide) (e+1))
    have nz : signed b (10^16) ≠ 0 := by have := signed_abs b (10^16); omega
    rw [make_pack c nz,signed_sign (by decide)]
    simp [candidate,signed_abs,signed_sign (q := 10^16) (by decide),v,increment_exact,carry]
  · rw [carry,if_neg a]
    exact IouAmountScale.narrowed (by omega) (by omega) _ _ _

theorem bump_eq (h : Normal x) (s : SameSign b x) (a : x ≠ zero) (c : Config) :
    make c (x.mantissa + signed b 1) x.exponent = successor b x := by
  have p : x.mantissa ≠ 0 := by
    rcases h with h|h
    · exact (a h).elim
    · omega
  have v := normalized h p
  have j := s.resolve_left a
  have q : x.mantissa + signed b 1 = signed b (x.mantissa.natAbs + 1) := by
    have f := signed_self x.mantissa
    rw [j] at f
    cases b <;> simp [signed] at * <;> omega
  rw [q,bump v.1 v.2.1,successor,if_neg a]

theorem adjust_eq (h : Normal x) (s : SameSign b x) (c : Config) (up : Bool) (r : Ratio) :
    adjust c b up r x =
      if r.hasRem && (up != b) then successor b x else .ok x := by
  unfold adjust
  split
  · by_cases a : x = zero
    · subst x
      cases b <;> rfl
    have p : x.mantissa ≠ 0 := by
      rcases h with h|h
      · exact (a h).elim
      · omega
    rw [if_neg p,bump_eq h s a]
  · rfl

theorem successor_overflow (h : Normal x) (b : Bool) :
    successor b x = .error .overflow ↔ x.mantissa.natAbs = 10^16-1 ∧ x.exponent = 80 := by
  rcases h with h|⟨l,u,i,j⟩
  · subst x; simp [successor,zero,StepNear.zero]
  have p : x ≠ zero := by intro a; subst x; contradiction
  rw [successor,if_neg p]
  unfold carry pack
  repeat' split
  all_goals first | contradiction | simp only [reduceCtorEq,not_false_eq_true,eq_self,true_iff,
    false_iff] <;> omega

theorem successor_units (h : Normal x) (s : SameSign b x) (a : x ≠ zero)
    (step : successor b x = .ok z) :
    units z = units x + signed b 1 * (10:Int)^(x.exponent+96).toNat := by
  have p : x.mantissa ≠ 0 := by rcases h with h|h; exact (a h).elim; omega
  have f := normalized h p
  have j := s.resolve_left a
  have q : signed b x.mantissa.natAbs = x.mantissa := by rw [←j,signed_self]
  have sum : signed b (x.mantissa.natAbs+1) = x.mantissa + signed b 1 := by
    cases b <;> simp [signed] at q ⊢ <;> omega
  rw [successor,if_neg a] at step
  unfold pack carry at step
  by_cases e : x.mantissa.natAbs+1 = 10^16
  · rw [if_pos e] at step
    split at step
    · contradiction
    split at step
    · simp only at *; omega
    rw [←Except.ok.inj step]
    unfold units
    dsimp
    rw [show (x.exponent+1+96).toNat = (x.exponent+96).toNat+1 by omega,
      Int.pow_succ,←Int.mul_assoc,Int.mul_right_comm,←Int.add_mul,←sum,e]
    congr 1
    cases b <;> decide
  · rw [if_neg e] at step
    split at step
    · contradiction
    split at step
    · simp only at *; omega
    rw [←Except.ok.inj step]
    unfold units
    dsimp
    rw [sum,Int.add_mul]

theorem ratio_eq (c : Config) (x : Amount) (n d : Nat) (up : Bool) (p : 0 < d) :
    let b := decide (x.mantissa < 0)
    let r := scaled x n d
    mulRatio c x n d up =
      match make c (signed b r.mag) r.exp with
      | .error err => .error err
      | .ok v => if r.hasRem && (up != b) then successor b v else .ok v := by
  simp only [mulRatio,if_neg (Nat.ne_of_gt p)]
  split
  · rename_i y hy; rw [hy]
  · rename_i y hy
    rw [hy]
    exact adjust_eq (make_normal hy) (make_sign _ _ _ hy) c up _

end XRPL.IouAmountAdjust
