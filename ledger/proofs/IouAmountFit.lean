import IouAmount

namespace XRPL.IouAmountFit
open IouAmount

theorem scan_eq {n a b : Nat} (p : n ≤ a) (q : n ≤ b) : scan a n = scan b n := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    cases a <;> cases b <;> simp only [scan]
    · split <;> first | rfl | omega
    · split <;> first | rfl | omega
    · split
      · rfl
      · congr 1; exact ih (n/10) (Nat.div_lt_self (by omega) (by decide)) (by omega) (by omega)

theorem floor_unfold (n : Nat) :
    floorLog n = if n < 10 then 0 else floorLog (n/10)+1 := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold floorLog
    rw [scan]
    split
    · rfl
    · rw [scan_eq (by omega) (Nat.le_refl _)]

theorem floor_bounds {n : Nat} (p : 0 < n) :
    10^floorLog n ≤ n ∧ n < 10^(floorLog n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [floor_unfold]
    split
    · simp only [Nat.zero_add,Nat.pow_zero]; omega
    · have h := ih (n/10) (Nat.div_lt_self p (by decide)) (by omega)
      rw [Nat.pow_succ 10 (floorLog (n/10) + 1), Nat.pow_succ]
      rw [Nat.pow_succ] at h
      omega

theorem floor_eq {n k : Nat} (lo : 10^k ≤ n) (hi : n < 10^(k+1)) :
    floorLog n = k := by
  have ⟨a,b⟩ := floor_bounds (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo)
  by_cases h : floorLog n = k
  · exact h
  rcases Nat.lt_or_gt_of_ne h with he|he
  · have := Nat.pow_le_pow_right (n := 10) (by decide) (show floorLog n + 1 ≤ k by omega)
    omega
  · have := Nat.pow_le_pow_right (n := 10) (by decide) (show k + 1 ≤ floorLog n by omega)
    omega

theorem ceil_bound (n : Nat) : n ≤ 10^ceilLog n := by
  by_cases p : n = 0
  · subst n; exact Nat.zero_le _
  unfold ceilLog
  dsimp
  split
  · assumption
  · exact Nat.le_of_lt (floor_bounds (Nat.pos_of_ne_zero p)).2

theorem ceil_le {n k : Nat} (p : n ≤ 10^k) : ceilLog n ≤ k := by
  by_cases z : n = 0
  · subst n; simp [ceilLog,floorLog,scan]
  have h := (floor_bounds (Nat.pos_of_ne_zero z)).1
  by_cases g : k < floorLog n
  · have := Nat.pow_lt_pow_of_lt (a := 10) (by decide) g
    omega
  unfold ceilLog
  dsimp
  split
  · omega
  · by_cases e : k = floorLog n
    · subst k; contradiction
    · omega

theorem fit_bounds {n : Nat} (p : 0 < n) (k : Nat) (e : Int) (s : Bool) :
    10^k ≤ (fit k n e s).q ∧ (fit k n e s).q < 10^(k+1) := by
  have ⟨a,b⟩ := floor_bounds p
  unfold fit
  dsimp
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
  constructor
  · rw [← Nat.pow_add, show k + (floorLog n - k) = floorLog n + (k - floorLog n) by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ a
  · rw [← Nat.pow_add, show k + 1 + (floorLog n - k) = floorLog n + 1 + (k - floorLog n) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by decide))

theorem fit_exact {k n : Nat} (lo : 10^k ≤ n) (hi : n < 10^(k+1)) (e : Int) :
    fit k n e false = ⟨n,e,⟨0,false⟩⟩ := by
  simp [fit, floor_eq lo hi, IouAmount.guard, Nat.mod_one]

theorem signed_abs (b : Bool) (n : Nat) : (signed b n).natAbs = n := by
  cases b <;> simp [signed]

theorem signed_self (m : Int) : signed (decide (m < 0)) m.natAbs = m := by
  by_cases h : m < 0
  · simp [signed, h, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)]
  · simp [signed, h, Int.natAbs_of_nonneg (Int.not_lt.mp h)]

theorem increment_exact (c : Mode) (b : Bool) (n : Nat) :
    increment c b n ⟨0,false⟩ = false := by
  cases c <;> simp [increment, nonempty]

theorem carry_bounds {q : Nat} (lo : 10^15 ≤ q) (hi : q < 10^16) (e : Int) (up : Bool) :
    10^15 ≤ (carry (q + up.toNat) e).1 ∧ (carry (q + up.toNat) e).1 < 10^16 ∧
    e ≤ (carry (q + up.toNat) e).2 ∧ (carry (q + up.toNat) e).2 ≤ e + 1 := by
  cases up <;> unfold carry <;> split <;> simp only [Bool.toNat_true,Bool.toNat_false] at * <;> omega

def candidate (c : Config) (m e : Int) : Nat × Int :=
  let a := fit 15 m.natAbs e false
  carry (a.q + (increment c.mode (decide (m < 0)) a.q a.g).toNat) a.e

theorem candidate_bounds {m : Int} (h : m ≠ 0) (e : Int) (c : Config) :
    let p := candidate c m e
    let l := e + floorLog m.natAbs - 15
    10^15 ≤ p.1 ∧ p.1 < 10^16 ∧ l ≤ p.2 ∧ p.2 ≤ l + 1 := by
  have ⟨a,b⟩ := fit_bounds (n := m.natAbs) (by omega) 15 e false
  let t := fit 15 m.natAbs e false
  have adj : t.e = e + floorLog m.natAbs - 15 := by simp only [t,fit]; omega
  dsimp only [candidate]
  rw [←adj]
  exact carry_bounds a b t.e _

theorem candidate_exact {m : Int} (h : 10^15 ≤ m.natAbs) (b : m.natAbs < 10^16)
    (c : Config) (e : Int) : candidate c m e = (m.natAbs,e) := by
  simp [candidate, fit_exact h b e, increment_exact, carry, Nat.ne_of_lt b]

theorem make_pack (c : Config) {m : Int} (h : m ≠ 0) (e : Int) :
    make c m e = pack (decide (m < 0)) (candidate c m e) := by
  simp [make, h, candidate]

theorem make_exact {m e : Int} (h : 10^15 ≤ m.natAbs) (b : m.natAbs < 10^16)
    (l : -96 ≤ e) (u : e ≤ 80) (c : Config) :
    make c m e = .ok ⟨m,e⟩ := by
  rw [make_pack c (by omega) e, candidate_exact h b]
  simp [pack, Int.not_lt.mpr u, Int.not_lt.mpr l, signed_self]

theorem make_overflow (c : Config) (m e : Int) :
    make c m e = .error .overflow ↔ m ≠ 0 ∧ 80 < (candidate c m e).2 := by
  by_cases z : m = 0
  · simp [z,make]
  rw [make_pack c z]
  unfold pack
  split <;> simp_all <;> split <;> simp <;> omega

theorem make_underflow (c : Config) (m e : Int) :
    make c m e = .ok zero ↔ m = 0 ∨ (candidate c m e).2 < -96 := by
  by_cases z : m = 0
  · simp [z,make]
  have h := (candidate_bounds z e c).1
  rw [make_pack c z]
  unfold pack
  split
  · simp; omega
  split
  · simp_all
  · have hn : signed (decide (m < 0)) (candidate c m e).1 ≠ 0 := by
      have := signed_abs (decide (m < 0)) (candidate c m e).1
      omega
    simp_all [zero,StepNear.zero]

theorem make_normal {c : Config} {m e : Int} {a : Amount} (h : make c m e = .ok a) :
    Normal a := by
  by_cases z : m = 0
  · simp [z,make] at h; exact .inl h.symm
  have ⟨l,u,_⟩ := candidate_bounds z e c
  rw [make_pack c z] at h
  unfold pack at h
  split at h
  · contradiction
  split at h
  · exact .inl (Except.ok.inj h).symm
  · rw [←Except.ok.inj h]
    right
    simp only [signed_abs]
    omega

end XRPL.IouAmountFit
