import StepNearBinary

/-! PaySteps.cpp 35–55. Signed mantissas and truncation toward zero. -/
namespace XRPL.StepNear
set_option exponentiation.threshold 1100
open StepNearGrid
open StepNearBinary (rounded scale nearest conversion cast_bound compare_iff)

structure Amount where
  mantissa : Int
  exponent : Int
  deriving DecidableEq, Repr

def zero : Amount := ⟨0,-100⟩

def Normal (a : Amount) : Prop :=
  a = zero ∨ (10^15 ≤ a.mantissa.natAbs ∧ a.mantissa.natAbs < 10^16 ∧
    -96 ≤ a.exponent ∧ a.exponent ≤ 80)

/-- Bounds include the default-constructed zero as well as normalized amounts. -/
def Bounded (a : Amount) : Prop :=
  a.mantissa.natAbs < 10^16 ∧ -100 ≤ a.exponent ∧ a.exponent ≤ 80

def align (x y : Amount) : Int :=
  if x.exponent < y.exponent then x.mantissa.tdiv 10 else x.mantissa

def diff (x y : Amount) : Nat := (align x y - align y x).natAbs
def den (x y : Amount) : Nat := max (align x y).natAbs (align y x).natAbs

def eval (ratio : Nat → Nat → Bool) (expected actual : Amount) : Bool :=
  if (expected.exponent - actual.exponent).natAbs > 1 then false
  else if actual.exponent < -20 then true
  else if align expected actual = align actual expected then true
  else ratio (diff expected actual) (den expected actual)

def test (n d : Nat) : Bool :=
  decide (2^63 * StepNearBinary.cast n ≤ 9223372036854777 * StepNearBinary.cast d)

def checkNear := eval test

/-- Interpret each integer conversion by rounding to a finite word first.
Integer input conversions in this range produce integral values. -/
def converted (n : Nat) : Nat := units (rounded n 1) / scale

def binary (n d : Nat) : Bool :=
  decide (units (rounded (converted n) (converted d)) ≤ units (rounded 1 1000))

variable {x y : Amount} {n d : Nat}

theorem normal_bound (b : Normal x) : Bounded x := by
  rcases b with rfl | ⟨_,u,l,h⟩
  · unfold Bounded zero
    decide
  exact ⟨u,by omega,h⟩

theorem align_bound (b : Bounded x) : (align x y).natAbs < 10^16 := by
  have h := b.1
  unfold align
  split
  · rw [Int.natAbs_tdiv]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  exact h

theorem safe (h : Bounded x) (k : Bounded y) :
    (x.exponent - y.exponent).natAbs ≤ 180 ∧
    diff x y < 2^55 ∧ den x y < 2^54 ∧ (align x y ≠ align y x → 0 < den x y) := by
  have a := align_bound (y := y) h
  have b := align_bound (y := x) k
  have cap := Int.natAbs_sub_le (align x y) (align y x)
  unfold diff den
  unfold Bounded at h k
  omega

theorem integral_conversion (cap : n < 2^55) :
    converted n = StepNearBinary.cast n ∧ units (rounded n 1) = converted n * scale := by
  unfold converted
  rw [conversion cap,Nat.mul_div_cancel _ (show 0 < scale from Nat.two_pow_pos _)]
  exact ⟨rfl,rfl⟩

theorem exact_test (num : n < 2^55) (pos : 0 < d) (cap : d < 2^55) :
    test n d = binary n d := by
  unfold test binary
  rw [(integral_conversion num).1,(integral_conversion cap).1]
  simp only [compare_iff (cast_bound num).1 ((cast_bound cap).2.1 pos)]

theorem exact_check (a : Bounded x) (b : Bounded y) : checkNear x y = eval binary x y := by
  obtain ⟨_,m,h,v⟩ := safe a b
  unfold checkNear eval
  split
  · rfl
  split
  · rfl
  split
  · rfl
  next off => exact exact_test m (v off) (by omega)

theorem normalized (a : Normal x) (b : Normal y) : checkNear x y = eval binary x y :=
  exact_check (normal_bound a) (normal_bound b)

theorem iff_near :
    checkNear x y = true ↔ (x.exponent-y.exponent).natAbs ≤ 1 ∧
    (y.exponent < -20 ∨ align x y = align y x ∨
      2^63 * StepNearBinary.cast (diff x y) ≤ 9223372036854777 * StepNearBinary.cast (den x y)) := by
  unfold checkNear eval test
  split
  next h => simp [Nat.not_le.mpr h]
  split
  · simp only [true_iff]
    omega
  split <;> simp only [decide_eq_true_eq,true_iff] <;> omega

theorem gap (h : 1 < (x.exponent - y.exponent).natAbs) : checkNear x y = false :=
  if_pos h

theorem tiny (h : (x.exponent-y.exponent).natAbs ≤ 1) (t : y.exponent < -20) :
    checkNear x y = true := iff_near.mpr ⟨h,.inl t⟩

theorem same (x : Amount) : checkNear x x = true := by
  exact iff_near.mpr ⟨by omega,.inr (.inl rfl)⟩

theorem equal_aligned (h : (x.exponent-y.exponent).natAbs ≤ 1)
    (eq : align x y = align y x) : checkNear x y = true :=
  iff_near.mpr ⟨h,.inr (.inl eq)⟩

theorem opposite (a : Bounded x) (b : Bounded y) (exp : -20 ≤ y.exponent)
    (off : align x y ≠ align y x)
    (signs : (align x y ≤ 0 ∧ 0 ≤ align y x) ∨ (align y x ≤ 0 ∧ 0 ≤ align x y)) :
    checkNear x y = false := by
  have le : den x y ≤ diff x y := by unfold den diff; omega
  obtain ⟨_,_,c,v⟩ := safe a b
  have pos := (cast_bound (n := den x y) (by omega)).2.1 (v off)
  have cmp := StepNearBinary.cast_mono le
  rw [Bool.eq_false_iff,Ne,iff_near]
  omega

/-- Exact threshold in terms of the two unrounded integer inputs. -/
theorem threshold (num : n < 2^55) (cap : d < 10^16) : test n d = true ↔
    1000*n ≤ d ∨ 1000*n = d+1 ∧ 2^63 ≤ 1192*d := by
  rw [test,decide_eq_true_eq]
  unfold StepNearBinary.cast
  repeat' first | split | omega

theorem sharp (a : Bounded x) (b : Bounded y) (exp : -20 ≤ y.exponent) :
    checkNear x y = true ↔ (x.exponent-y.exponent).natAbs ≤ 1 ∧
    (1000*diff x y ≤ den x y ∨ 1000*diff x y = den x y + 1 ∧ 2^63 ≤ 1192*den x y) := by
  have cap : den x y < 10^16 :=
    Nat.max_lt.mpr ⟨align_bound a,align_bound b⟩
  rw [← threshold (safe a b).2.1 cap]
  unfold checkNear eval
  split
  next h => simp [Nat.not_le.mpr h]
  next h =>
    rw [if_neg (Int.not_lt.mpr exp),and_iff_right (by omega)]
    split
    next eq => simp [diff,eq,test,StepNearBinary.cast]
    rfl

theorem asymmetric :
    checkNear ⟨10^15,-20⟩ ⟨10^15,-21⟩ = true ∧
    checkNear ⟨10^15,-21⟩ ⟨10^15,-20⟩ = false := by decide

theorem one_extra :
    let a := (⟨9999999999999999,0⟩ : Amount)
    let b := (⟨9989999999999999,0⟩ : Amount)
    checkNear a b = true ∧ 1000 * diff a b = den a b + 1 ∧
    checkNear a ⟨9989999999999998,0⟩ = false := by decide

end XRPL.StepNear
