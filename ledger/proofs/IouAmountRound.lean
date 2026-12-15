import IouAmountFit

namespace XRPL.IouAmountRound
open IouAmount IouAmountFit

variable {r d q : Nat}

theorem digits_bound (h : r < d) (s : Bool) :
    (IouAmount.guard r d s).digits < 10^16 := by
  apply (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr
  rw [Nat.mul_comm (10^16)]
  exact Nat.mul_lt_mul_of_pos_right h (by decide)

theorem rem_iff (_h : 0 < d) (s : Bool) :
    nonempty (IouAmount.guard r d s) = true ↔ r ≠ 0 ∨ s = true := by
  by_cases z : r = 0
  · simp [z,nonempty,IouAmount.guard]
  simp [z,nonempty,IouAmount.guard]
  change (s = true ∨ ¬r*10^16%d = 0) ∨ ¬r*10^16/d = 0
  have e := Nat.div_add_mod (r*10^16) d
  by_cases a : r*10^16/d = 0
  · rw [a,Nat.mul_zero] at e
    exact .inl (.inr (by omega))
  · exact .inr a

theorem over_half (h : 0 < d) :
    ((IouAmount.guard r d false).digits > 5*10^15 ∨
     ((IouAmount.guard r d false).digits = 5*10^15 ∧
      (IouAmount.guard r d false).sticky = true)) ↔ 2*r > d := by
  let n := r * 10^16
  have f : 5*10^15 ≤ n/d ↔ d ≤ 2*r :=
    (Nat.le_div_iff_mul_le h).trans (by dsimp [n]; omega)
  have g : 5*10^15 < n/d ↔ 5*10^15*d + d ≤ n :=
    (Nat.le_div_iff_mul_le h).trans (by rw [Nat.succ_mul])
  have e : n/d = 5*10^15 → n%d = n - 5*10^15*d := by
    intro t
    have a := Nat.div_add_mod n d
    rw [t,Nat.mul_comm d] at a
    omega
  change n/d > 5*10^15 ∨ (n/d = 5*10^15 ∧ (false || (n % d != 0)) = true) ↔ 2*r > d
  simp only [Bool.false_or, bne_iff_ne]
  by_cases t : n/d = 5*10^15
  · rw [e t]; dsimp [n] at *; omega
  · dsimp [n] at *; omega

theorem half_even (h : 0 < d) :
    increment .nearest false q (IouAmount.guard r d false) = true ↔
      d < 2*r ∨ (d = 2*r ∧ q%2 = 1) := by
  have a := over_half (r := r) h
  have b : 5*10^15 ≤ (IouAmount.guard r d false).digits ↔ d ≤ 2*r :=
    (Nat.le_div_iff_mul_le h).trans (by omega)
  simp only [increment,decide_eq_true_eq]
  by_cases odd : q%2 = 1
  · simp only [odd, or_true, and_true]
    omega
  · simp only [odd, or_false,and_false]
    exact a

def rounds (mode : Mode) (negative : Bool) (q r d : Nat) : Prop :=
  match mode with
  | .nearest => d < 2*r ∨ (d = 2*r ∧ q % 2 = 1)
  | .towardZero => False
  | .down => negative = true ∧ r ≠ 0
  | .up => negative = false ∧ r ≠ 0

theorem rounds_iff (h : 0 < d) (m : Mode) (b : Bool) :
    increment m b q (IouAmount.guard r d false) = true ↔ rounds m b q r d := by
  cases m with
  | nearest => exact half_even h
  | _ => simp [increment,rounds,rem_iff h]

theorem nearest_step {n : Nat} {rise : Bool} (_p : 0 < d) (v : r < d)
    (e : q*d+r = n) (a : rise = true ↔ d < 2*r ∨ (d = 2*r ∧ q%2 = 1)) :
    (2*n ≤ 2*(q + rise.toNat)*d + d ∧ 2*(q + rise.toNat)*d ≤ 2*n + d) ∧
    (2*r = d → (q + rise.toNat) % 2 = 0) := by
  cases rise <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.mul_assoc,Nat.add_mul,
    Nat.one_mul,Nat.zero_mul,Bool.false_eq_true, true_iff,false_iff] at * <;> omega

/-- A full unit in the denominator separates consecutive answers, including
the carry across 9,999,999,999,999,999. -/
theorem nearest_error (n : Nat) (p : 0 < d) (b : Bool) :
    let rise := increment .nearest b (n / d) (IouAmount.guard (n % d) d false)
    let out := n/d + rise.toNat
    (2*n ≤ 2*out*d + d ∧ 2*out*d ≤ 2*n + d) ∧
    (2*(n % d) = d → out % 2 = 0) := by
  have e := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at e
  have v := Nat.mod_lt n p
  let rise := increment .nearest b (n / d) (IouAmount.guard (n % d) d false)
  have a : rise = true ↔ d < 2*(n%d) ∨ (d = 2*(n%d) ∧ n/d%2 = 1) := rounds_iff p .nearest b
  exact nearest_step p v e a

end XRPL.IouAmountRound
