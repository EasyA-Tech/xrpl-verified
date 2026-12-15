import Std

/-! Nonnegative finite binary64 numbers. One unit denotes 2^(-1074).
The significand includes the hidden bit for normal numbers. -/
namespace XRPL.StepNearGrid

structure Word where
  m : Nat
  e : Nat
  deriving DecidableEq, Repr

def Valid (p : Word) : Prop :=
  p.m < 2^53 ∧ (p.e = 0 ∨ 2^52 ≤ p.m) ∧ p.e ≤ 2045

def units (p : Word) : Nat := p.m * 2^p.e

def Adjacent (p q : Word) : Prop :=
  Valid p ∧ Valid q ∧ units p < units q ∧
  (∀ w, Valid w → units w ≤ units p ∨ units q ≤ units w) ∧
  (p.m % 2 = 0 ↔ q.m % 2 ≠ 0)

/-- Midpoint inequalities against every representable value. The target
is n/d in units of 2^(-1074). A tie requires even significand. -/
def Nearest (n d : Nat) (p : Word) : Prop :=
  Valid p ∧
  (∀ w, Valid w → units w < units p →
    (units w + units p) * d < 2*n ∨ ((units w + units p) * d = 2*n ∧ p.m % 2 = 0)) ∧
  (∀ w, Valid w → units p < units w →
    2*n < (units p + units w) * d ∨ (2*n = (units p + units w) * d ∧ p.m % 2 = 0))

def following (p : Word) : Word :=
  if p.m + 1 = 2^53 then ⟨2^52,p.e+1⟩ else ⟨p.m+1,p.e⟩

variable {p q w : Word} {n d : Nat}

theorem next_value (p : Word) : units (following p) = (p.m+1) * 2^p.e := by
  unfold following
  split
  next h =>
    change 2^52 * 2^(p.e+1) = _
    rw [h, Nat.pow_succ 2 p.e, ← Nat.mul_assoc, Nat.mul_right_comm]
  next => rfl

theorem lower_strict (a : Valid p) (b : Valid w) (h : w.e < p.e) : units w < units p := by
  have hi := b.1
  have lo : 2^52 ≤ p.m := a.2.1.resolve_left (by omega)
  calc
    units w < 2^53 * 2^w.e := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)
    _ = 2^52 * 2^(w.e+1) := by
      rw [Nat.pow_succ 2 w.e, ← Nat.mul_assoc, Nat.mul_right_comm]
    _ ≤ units p := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide) h)

theorem same_m (a : Valid p) (b : Valid w) (eq : units p = units w) : p.m = w.m := by
  rcases Nat.lt_trichotomy p.e w.e with l | l | l
  · have := lower_strict b a l
    omega
  · unfold units at eq
    rw [l] at eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) eq
  · have := lower_strict a b l
    omega

theorem next_adjacent (a : Valid p) (e : p.e < 2045) : Adjacent p (following p) := by
  have hi := a.1
  have low := a.2.1
  refine ⟨a,?_,?_,?_,?_⟩
  · unfold following
    split <;> simp only [Valid] <;> omega
  · rw [next_value]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)
  · intro v hv
    rw [next_value]
    rcases Nat.lt_trichotomy v.e p.e with h | h | h
    · exact .inl (Nat.le_of_lt (lower_strict a hv h))
    · unfold units
      rw [h]
      rcases Nat.lt_or_ge p.m v.m with j | j
      · exact .inr (Nat.mul_le_mul_right _ j)
      · exact .inl (Nat.mul_le_mul_right _ j)
    · have lo := hv.2.1.resolve_left (by omega)
      right
      calc
        _ ≤ 2^53 * 2^p.e := Nat.mul_le_mul_right _ hi
        _ = 2^52 * 2^(p.e+1) := by
          rw [Nat.pow_succ 2 p.e, ← Nat.mul_assoc, Nat.mul_right_comm]
        _ ≤ units v := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide) h)
  · unfold following
    split <;> simp only <;> omega

def choose (n d : Nat) (p q : Word) : Word :=
  let mid := (units p + units q) * d
  if 2*n < mid ∨ 2*n = mid ∧ p.m % 2 = 0 then p else q

theorem choose_nearest (adj : Adjacent p q) (pos : 0 < d)
    (lo : units p * d ≤ n) (hi : n ≤ units q * d) :
    Nearest n d (choose n d p q) := by
  obtain ⟨a,b,h,gap,parity⟩ := adj
  simp only [choose]
  split
  next test =>
    refine ⟨a,?_,?_⟩
    · intro v _ lt
      have lt' := Nat.mul_lt_mul_of_pos_right lt pos
      rw [Nat.add_mul]
      omega
    · intro v hv lt
      have le := (gap v hv).resolve_left (by omega)
      have bd := Nat.mul_le_mul_right d le
      rw [Nat.add_mul]
      rw [Nat.add_mul] at test
      omega
  next test =>
    refine ⟨b,?_,?_⟩
    · intro v hv lt
      have le := (gap v hv).resolve_right (by omega)
      have bd := Nat.mul_le_mul_right d le
      rw [Nat.add_mul]
      rw [Nat.add_mul] at test
      omega
    · intro v _ lt
      have lt' := Nat.mul_lt_mul_of_pos_right lt pos
      rw [Nat.add_mul]
      omega

/-- Compare a rounded quotient at an adjacent pair. At a midpoint the
left endpoint wins precisely when its significand is even. -/
theorem midpoint (adj : Adjacent p q) (pos : 0 < d) (near : Nearest n d w) :
    units w ≤ units p ↔
    2*n < (units p + units q)*d ∨ (2*n = (units p + units q)*d ∧ p.m % 2 = 0) := by
  obtain ⟨a,b,h,gap,parity⟩ := adj
  have sep : ∀ u v, u < v → u * d < v * d :=
    fun _ _ lt => Nat.mul_lt_mul_of_pos_right lt pos
  constructor
  · intro le
    have cmp := near.2.2 q b (by omega)
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · have := sep _ _ lt
      rw [Nat.add_mul]
      rw [Nat.add_mul] at cmp
      omega
    · rw [eq] at cmp
      rw [same_m near.1 a eq] at cmp
      exact cmp
  · intro test
    rcases gap w near.1 with le | ge
    · exact le
    have cmp := near.2.1 p a (by omega)
    rcases Nat.lt_or_eq_of_le ge with lt | eq
    · have := sep _ _ lt
      rw [Nat.add_mul] at test cmp
      omega
    · have same := same_m b near.1 eq
      rw [← eq, ← same] at cmp
      omega

/-- Any correctly rounded result agrees with the adjacent choice. -/
theorem unique_between (adj : Adjacent p q) (pos : 0 < d) (near : Nearest n d w)
    (lo : units p * d ≤ n) (hi : n ≤ units q * d) :
    units w = units (choose n d p q) := by
  have l : units p ≤ units w := by
    by_cases lt : units w < units p
    · have s := near.2.2 p adj.1 lt
      have b := Nat.mul_lt_mul_of_pos_right lt pos
      rw [Nat.add_mul] at s
      omega
    omega
  have u : units w ≤ units q := by
    by_cases lt : units q < units w
    · have s := near.2.1 q adj.2.1 lt
      have b := Nat.mul_lt_mul_of_pos_right lt pos
      rw [Nat.add_mul] at s
      omega
    omega
  have cut := midpoint adj pos near
  have gap := adj.2.2.2.1 w near.1
  simp only [choose]
  split <;> omega

end XRPL.StepNearGrid
