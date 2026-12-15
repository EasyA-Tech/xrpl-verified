import IouAmountScale

/-! Termination of the decimal recovery step on aligned, non-cancelling
magnitudes. This proves the explicit fuel in grow suffices. -/
namespace XRPL.IouAmountGrow
open IouAmount IouAmountRound

variable {c : Config} {s : Slot}

def more (c : Config) (s : Slot) : Bool :=
  let lo := 10^depth c
  if corrected c then decide (s.q < lo*1000) && nonempty s.g
  else decide (s.q < lo ∧ s.q*10 ≤ cap)

def next (s : Slot) : Slot := ⟨s.q*10 - s.g.digits/10^15, s.e-1, pop s.g⟩

theorem step (c : Config) (s : Slot) (t : Nat) :
    grow c (t+1) s = if more c s then grow c t (next s) else s := by
  rw [grow]
  rfl

theorem next_guard (s : Slot) : (next s).g.digits < 10^16 := by
  unfold next pop
  dsimp
  have := Nat.mod_lt s.g.digits (show 0 < 10^15 by decide)
  omega

theorem grow_done (c : Config) {t : Nat} (h : s.g.digits < 10^16)
    (p : 10^21 ≤ (s.q-1)*10^t) : more c (grow c t s) = false := by
  induction t generalizing s with
  | zero =>
    rw [grow]
    rw [Nat.pow_zero,Nat.mul_one] at p
    have b : 10^depth c ≤ 10^18 := by unfold depth; split <;> decide
    simp only [more]
    split <;> simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not] <;> omega
  | succ t ih =>
    rw [step]
    split
    · have g : (s.q-1)*10 ≤ (next s).q-1 := by unfold next; dsimp; omega
      rw [Nat.pow_succ 10 t,Nat.mul_comm (10^t),←Nat.mul_assoc] at p
      exact ih (next_guard s) (Nat.le_trans p (Nat.mul_le_mul_right _ g))
    · simp_all

theorem recover_done (c : Config) (h : s.g.digits < 10^16)
    (p : 0 < s.q) (a : 2 ≤ s.q ∨ (pop s.g).digits = 0) :
    more c (grow c 24 s) = false := by
  rw [step]
  split
  · rw [step]
    split
    · have t := next_guard s
      have g : 2 ≤ (next (next s)).q := by
        have w : (next s).g.digits = (pop s.g).digits := rfl
        have v : (next (next s)).q = (next s).q*10 - (next s).g.digits/10^15 := rfl
        have j : (next s).q = s.q*10 - s.g.digits/10^15 := rfl
        omega
      exact grow_done c (next_guard _) (by omega)
    · simp_all
  · simp_all

theorem more_closed (c : Config) {t : Nat} (p : more c (grow c t s) = false) (u : Nat) :
    grow c (t+u) s = grow c t s := by
  induction t generalizing s with
  | zero =>
    rw [Nat.zero_add,grow] at *
    cases u
    · rfl
    · simp [step,p]
  | succ t ih =>
    rw [Nat.succ_add, step, step c s t]
    rw [step] at p
    split <;> simp_all

def diff (a : Aligned) : Slot :=
  ⟨a.big-a.small + (a.small-a.big),a.e,a.g⟩

theorem gap (k : Nat) {n m t : Nat}
    (a : 10^k ≤ n) (b : m < 10^(k+1)) (hi : 15 ≤ k)
    (h : t = 0 → n ≠ m) :
    let r := m / 10^t
    let q := n-r + (r-n)
    0 < q ∧ (2 ≤ q ∨ (pop (IouAmount.guard (m % 10^t) (10^t))).digits = 0) := by
  dsimp only
  rw [Nat.pow_succ] at b
  have p := Nat.pow_le_pow_right (n := 10) (by decide) hi
  cases t with
  | zero =>
    simp [pop,IouAmount.guard,Nat.mod_one]
    omega
  | succ t =>
    cases t with
    | zero =>
      rw [show 10^(0+1) = 10 by decide]
      have d : (pop (IouAmount.guard (m % 10) 10)).digits = 0 := by
        simp only [pop,IouAmount.guard]; omega
      omega
    | succ t =>
      have hd := Nat.pow_le_pow_right (n := 10) (by decide) (show 2 ≤ t+1+1 by omega)
      have hm := Nat.div_le_div_left hd (show 0 < 10^2 by decide) (a := m)
      omega

theorem aligned_done (x y : Amount)
    (order : y.exponent ≤ x.exponent)
    (lo : 10^depth c ≤ x.mantissa.natAbs)
    (hi : y.mantissa.natAbs < 10^(depth c + 1))
    (nz : x.exponent = y.exponent → x.mantissa.natAbs ≠ y.mantissa.natAbs) :
    more c (grow c 24 (diff (align c x y))) = false := by
  let t := (x.exponent - y.exponent).toNat
  let v := if corrected c then min 3 (t - trim t y.mantissa.natAbs) else 0
  let n := x.mantissa.natAbs
  let m := y.mantissa.natAbs
  have first : 10^depth c ≤ n * 10^v :=
    Nat.le_trans lo (Nat.le_mul_of_pos_right n (Nat.pow_pos (by decide)))
  have k : 15 ≤ depth c := by unfold depth; split <;> decide
  have dist : t-v = 0 → n*10^v ≠ m := by
    intro e
    by_cases u : v = 0
    · have same : x.exponent = y.exponent := by unfold t at e; omega
      rw [u,Nat.pow_zero,Nat.mul_one]
      exact nz same
    · have a := Nat.mul_le_mul lo
        (Nat.pow_le_pow_right (n := 10) (by decide) (show 1 ≤ v by omega))
      rw [Nat.pow_succ] at hi
      dsimp only [n,m]; omega
  have a := gap (depth c) first hi k dist
  exact recover_done c (digits_bound (Nat.mod_lt _ (Nat.pow_pos (by decide))) false) a.1 a.2

end XRPL.IouAmountGrow
