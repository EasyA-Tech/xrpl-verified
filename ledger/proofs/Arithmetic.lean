import Std

/-!
Integer models of arithmetic in XRPLF/rippled 3.5.0,
fc46e966d221aea0b78d9d3088c5c0be4151b79f. Signed division uses Int.tdiv
(truncation toward zero). See Arithmetic.md for correspondence and limitations.
-/
namespace XRPL.Arithmetic

abbrev lo : Int := -9223372036854775808
abbrev hi : Int := 9223372036854775807
abbrev fits (x : Int) := lo ≤ x ∧ x ≤ hi
def expected (x : Int) : Option Int := if fits x then some x else none

theorem expected_some {x v : Int} : expected x = some v ↔ fits x ∧ x = v := by
  unfold expected
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => ⟨h, e⟩, fun p => p.2⟩
  · rename_i h
    exact ⟨fun e => by contradiction, fun p => False.elim (h p.1)⟩

theorem expected_none {x : Int} : expected x = none ↔ ¬ fits x := by
  unfold expected
  split <;> simp_all

/-- This is a proof tool. No machine division by a negative lower bound is
    introduced. Magnitudes in this lemma are unbounded natural numbers. -/
theorem quotient_iff {x y d : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) :
    x ≤ y.tdiv d ↔ x * d ≤ y := by
  have dp : 0 < d.natAbs := by omega
  have hm : (x.natAbs : Int) ≤ (y.natAbs : Int).tdiv (d.natAbs : Int) ↔
      (x.natAbs : Int) * (d.natAbs : Int) ≤ (y.natAbs : Int) := by
    rw [← Int.ofNat_tdiv, ← Int.ofNat_mul, Int.ofNat_le, Int.ofNat_le]
    exact Nat.le_div_iff_mul_le dp
  rwa [Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy,
    Int.natAbs_of_nonneg (by omega : 0 ≤ d)] at hm

theorem positive_positive {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    ¬ (a > hi.tdiv b) ↔ fits (a * b) := by
  have q := quotient_iff (by omega : 0 ≤ a) (by decide : 0 ≤ hi) hb
  have p := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ b)
  unfold fits lo hi at *
  omega

theorem positive_negative {a b : Int} (ha : 0 < a) (hb : b < 0) :
    ¬ (b < lo.tdiv a) ↔ fits (a * b) := by
  have q := quotient_iff (by omega : 0 ≤ -b) (by decide : 0 ≤ -lo) ha
  have p := Int.mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ a)
  rw [Int.neg_tdiv, Int.neg_mul, Int.mul_comm b a] at q
  rw [Int.neg_mul, Int.mul_comm b a] at p
  unfold fits lo hi at *
  omega

theorem negative_positive {a b : Int} (ha : a < 0) (hb : 0 < b) :
    ¬ (a < lo.tdiv b) ↔ fits (a * b) := by
  have q := quotient_iff (by omega : 0 ≤ -a) (by decide : 0 ≤ -lo) hb
  have p := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ b)
  rw [Int.neg_tdiv, Int.neg_mul] at q
  rw [Int.neg_mul] at p
  unfold fits lo hi at *
  omega

theorem negative_negative {a b : Int} (ha : a < 0) (hb : b < 0) :
    ¬ (b < hi.tdiv a) ↔ fits (a * b) := by
  have q := quotient_iff (by omega : 0 ≤ -b) (by decide : 0 ≤ hi) (by omega : 0 < -a)
  have p := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : a ≤ 0) (by omega : b ≤ 0)
  rw [Int.tdiv_neg, Int.neg_mul_neg, Int.mul_comm b a] at q
  unfold fits lo hi at *
  omega

/-- Manual transcription of the sign branches in MathUtilities.h, lines 47–65. -/
def checkedMul (a b : Int) : Option Int :=
  if a = 0 ∨ b = 0 then some 0
  else if a > 0 then
    if b > 0 then
      if a > hi.tdiv b then none else some (a * b)
    else
      if b < lo.tdiv a then none else some (a * b)
  else if b > 0 then
    if a < lo.tdiv b then none else some (a * b)
  else
    if b < hi.tdiv a then none else some (a * b)

theorem guard_correct {p : Prop} [Decidable p] {x : Int} (ok : ¬p ↔ fits x) :
    (if p then none else some x) = expected x := by
  unfold expected
  by_cases h : p
  · have hn : ¬ fits x := fun hf => ok.mpr hf h
    rw [if_pos h, if_neg hn]
  · rw [if_neg h, if_pos (ok.mp h)]

theorem checkedMul_exact (a b : Int) : checkedMul a b = expected (a * b) := by
  unfold checkedMul
  split
  · rename_i h
    rcases h with h | h <;> rw [h] <;> simp only [Int.mul_zero, Int.zero_mul] <;> rfl
  · split
    · split
      · exact guard_correct (positive_positive (by omega) (by omega))
      · exact guard_correct (positive_negative (by omega) (by omega))
    · split
      · exact guard_correct (negative_positive (by omega) (by omega))
      · exact guard_correct (negative_negative (by omega) (by omega))


theorem checkedMul_success {a b v : Int} :
    checkedMul a b = some v ↔ fits (a * b) ∧ a * b = v := by
  rw [checkedMul_exact, expected_some]

theorem checkedMul_reject {a b : Int} : checkedMul a b = none ↔ ¬ fits (a * b) := by
  rw [checkedMul_exact, expected_none]

theorem checkedMul_comm (a b : Int) : checkedMul a b = checkedMul b a := by
  rw [checkedMul_exact, checkedMul_exact, Int.mul_comm]

theorem nonnegative_quotient {x d : Int} (hx : 0 ≤ x) (hd : 0 < d) :
    0 ≤ x.tdiv d ∧ x.tdiv d ≤ x := by
  have h := Nat.div_le_self x.natAbs d.natAbs
  have hc := Int.ofNat_le.mpr h
  have hn : 0 ≤ ((x.natAbs / d.natAbs : Nat) : Int) := Int.ofNat_nonneg _
  rw [Int.ofNat_tdiv, Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg (by omega : 0 ≤ d)] at hn hc
  exact ⟨hn, hc⟩

/-- Preconditions for C++ signed division and representability of its quotient. -/
def safeDiv (x d : Int) : Prop := d ≠ 0 ∧ ¬(x = lo ∧ d = -1) ∧ fits (x.tdiv d)

theorem min_pos_div {d : Int} (hd : 0 < d) : safeDiv lo d := by
  have h := nonnegative_quotient (by decide : 0 ≤ -lo) hd
  rw [Int.neg_tdiv] at h
  unfold safeDiv fits lo hi at *
  omega

theorem max_nonzero_div {d : Int} (hd : d ≠ 0) : safeDiv hi d := by
  by_cases hp : 0 < d
  · have h := nonnegative_quotient (by decide : 0 ≤ hi) hp
    unfold safeDiv fits lo hi at *
    omega
  · have h := nonnegative_quotient (by decide : 0 ≤ hi) (by omega : 0 < -d)
    rw [Int.tdiv_neg] at h
    unfold safeDiv fits lo hi at *
    omega

theorem checkedMul_guard_safe (a b : Int) :
    if a = 0 ∨ b = 0 then True
    else if a > 0 then
      if b > 0 then safeDiv hi b else safeDiv lo a
    else if b > 0 then safeDiv lo b else safeDiv hi a := by
  split
  · trivial
  · split <;> split <;> first | exact min_pos_div (by omega) | exact max_nonzero_div (by omega)


def checkedAdd (a b : Int) : Option Int :=
  if (b > 0 ∧ a > hi - b) ∨ (b < 0 ∧ a < lo - b) then none else some (a + b)

def checkedSub (a b : Int) : Option Int :=
  if (b > 0 ∧ a < lo + b) ∨ (b < 0 ∧ a > hi + b) then none else some (a - b)

theorem checkedAdd_exact {a : Int} (ha : fits a) (b : Int) :
    checkedAdd a b = expected (a + b) := by
  unfold checkedAdd
  apply guard_correct
  unfold fits at *
  omega

theorem checkedSub_exact {a : Int} (ha : fits a) (b : Int) :
    checkedSub a b = expected (a - b) := by
  unfold checkedSub
  apply guard_correct
  unfold fits at *
  omega

theorem add_sub_thresholds_safe {b : Int} (hb : fits b) :
    (b > 0 → fits (hi - b) ∧ fits (lo + b)) ∧
    (b < 0 → fits (lo - b) ∧ fits (hi + b)) := by
  unfold fits lo hi at *
  omega

/-- A successful value of the checked subexpressions in Fees::accountReserve.
    The caller's exception or legacy behavior after a failed check is outside
    the returned-value specification. -/
def checkedReserve (base inc : Int) (owners accounts : Nat) : Option Int := do
  let a ← checkedMul base accounts
  let b ← checkedMul inc owners
  checkedAdd a b

def reserve (base inc : Int) (owners accounts : Nat) : Int :=
  base * (accounts : Int) + inc * (owners : Int)

theorem reserve_exact {base inc : Int} (owners accounts : Nat)
    (hb : 0 ≤ base) (hi' : 0 ≤ inc) :
    checkedReserve base inc owners accounts = expected (reserve base inc owners accounts) := by
  have ha := Int.mul_nonneg hb (Int.ofNat_nonneg accounts)
  have hd := Int.mul_nonneg hi' (Int.ofNat_nonneg owners)
  unfold checkedReserve reserve
  rw [checkedMul_exact, checkedMul_exact]
  by_cases h₁ : fits (base * (accounts : Int))
  · have e₁ := expected_some.mpr ⟨h₁, rfl⟩
    rw [e₁]
    by_cases h₂ : fits (inc * (owners : Int))
    · have e₂ := expected_some.mpr ⟨h₂, rfl⟩
      rw [e₂]
      exact checkedAdd_exact h₁ _
    · rw [expected_none.mpr h₂]
      have tooHigh : ¬ fits (base * (accounts : Int) + inc * (owners : Int)) := by
        unfold fits lo hi at *
        omega
      rw [expected_none.mpr tooHigh]
      rfl
  · rw [expected_none.mpr h₁]
    have tooHigh : ¬ fits (base * (accounts : Int) + inc * (owners : Int)) := by
      unfold fits lo hi at *
      omega
    rw [expected_none.mpr tooHigh]
    rfl


theorem reserve_monotone {base inc : Int} {o₁ a₁ o₂ a₂ : Nat} (hb : 0 ≤ base) (hi' : 0 ≤ inc)
    (ho : o₁ ≤ o₂) (ha : a₁ ≤ a₂) : reserve base inc o₁ a₁ ≤ reserve base inc o₂ a₂ :=
  Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ha) hb)
    (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ho) hi')

theorem reserve_success {base inc : Int} (owners accounts : Nat) (hb : 0 ≤ base) (hi' : 0 ≤ inc) :
    checkedReserve base inc owners accounts = some (reserve base inc owners accounts) ↔
    reserve base inc owners accounts ≤ hi := by
  have ha := Int.mul_nonneg hb (Int.ofNat_nonneg accounts)
  have hd := Int.mul_nonneg hi' (Int.ofNat_nonneg owners)
  rw [reserve_exact _ _ hb hi', expected_some]
  unfold fits reserve lo hi
  omega

abbrev max32 : Nat := 4294967295

theorem count_representable (n : Nat) (h : n ≤ max32) : fits (n : Int) := by
  unfold fits lo hi max32 at *
  omega

/-- Sharp uniform threshold over the complete uint32 count domain for
    nonnegative base and increment, independent of ledger reachability. -/
theorem reserve_all_counts_iff {base inc : Int} (hb : 0 ≤ base) (hi' : 0 ≤ inc) :
    (∀ owners accounts : Nat, owners ≤ max32 → accounts ≤ max32 →
      checkedReserve base inc owners accounts = some (reserve base inc owners accounts)) ↔
    base + inc ≤ 2147483648 := by
  have full : reserve base inc max32 max32 ≤ hi ↔ base + inc ≤ 2147483648 := by
    change base * 4294967295 + inc * 4294967295 ≤ 9223372036854775807 ↔ _
    omega
  constructor
  · intro h
    exact full.mp ((reserve_success _ _ hb hi').mp (h _ _ (Nat.le_refl _) (Nat.le_refl _)))
  · intro h o a ho ha
    apply (reserve_success _ _ hb hi').mpr
    exact Int.le_trans (reserve_monotone hb hi' ho ha) (full.mpr h)

-- Regression checks for asymmetry, truncation and the representability boundary.
example : checkedMul lo (-1) = none := by decide
example : checkedMul (-1) lo = none := by decide
example : checkedMul lo 1 = some lo := by decide
example : checkedMul lo 0 = some 0 := by decide
example : checkedMul 3 (-3074457345618258602) = some (-9223372036854775806) := by decide
example : checkedMul 3 (-3074457345618258603) = none := by decide
example : checkedReserve 2147483648 0 max32 max32 = some 9223372034707292160 := by decide
example : checkedReserve 2147483648 1 max32 max32 = none := by decide

#print axioms quotient_iff
#print axioms checkedMul_exact
#print axioms checkedMul_guard_safe
#print axioms checkedMul_success
#print axioms checkedMul_reject
#print axioms checkedMul_comm
#print axioms checkedAdd_exact
#print axioms checkedSub_exact
#print axioms add_sub_thresholds_safe
#print axioms reserve_exact
#print axioms reserve_monotone
#print axioms reserve_success
#print axioms reserve_all_counts_iff


/-- The mixed unsigned/signed sum wraps modulo 2^32 before comparisons. -/
def confineOwnerCount (current delta : Int) : Int :=
  let wrapped := (current + delta) % 4294967296
  if delta > 0 then
    if wrapped < current then 4294967295 else wrapped
  else if wrapped > current then 0 else wrapped

theorem confine_exact {c d : Int} (hc : 0 ≤ c ∧ c ≤ 4294967295)
    (hd : -2147483648 ≤ d ∧ d ≤ 2147483647) :
    confineOwnerCount c d = min 4294967295 (max 0 (c + d)) := by
  unfold confineOwnerCount
  dsimp only
  split <;> split <;> omega

/-- Mathematical and 64-bit unsigned models of calculatePercent. -/
def percentage (count total : Nat) : Nat :=
  (min count total * 100 + total - 1) / total

abbrev modulus : Nat := 18446744073709551616

def percentage64 (count total : Nat) : Nat :=
  let scaled := (min count total * 100) % modulus
  let sum := (scaled + total) % modulus
  let top := (sum + modulus - 1) % modulus
  top / total

theorem percentage_no_wrap {count total : Nat}
    (ht : 0 < total) (safe : min count total * 100 + total < modulus) :
    percentage64 count total = percentage count total := by
  unfold percentage64 percentage
  dsimp only
  have hm : min count total * 100 < modulus := by omega
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt safe]
  have h : (min count total * 100 + total + modulus - 1) % modulus =
      min count total * 100 + total - 1 := by
    unfold modulus at *
    omega
  rw [h]

theorem percentage_threshold (count p : Nat) {total : Nat} (ht : 0 < total) :
    percentage count total ≤ p ↔ min count total * 100 ≤ p * total := by
  unfold percentage
  have h := Nat.div_lt_iff_lt_mul (x := min count total * 100 + total - 1)
    (y := p + 1) ht
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem percentage64_exact {count total : Nat} (ht : 0 < total) (bound : total ≤ max32) :
    percentage64 count total ≤ 100 ∧
    (∀ p, percentage64 count total ≤ p ↔ min count total * 100 ≤ p * total) := by
  have h : min count total * 100 + total < modulus := by
    unfold modulus max32 at *
    omega
  rw [percentage_no_wrap ht h]
  exact ⟨(percentage_threshold count 100 ht).mpr (by omega),
    fun p => percentage_threshold count p ht⟩

#print axioms confine_exact
#print axioms percentage64_exact

end XRPL.Arithmetic
