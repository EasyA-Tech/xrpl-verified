import DirectIou

/-! The cache compares binary64 values to 1.01. The low candidate has an
    odd significand, so a tie at its upper midpoint goes to the next word. -/
namespace XRPL.DirectIouBinary
open StepNearGrid
open StepNearBinary (rounded scale nearest cast cast_bound)
open DirectIou (wide)
set_option exponentiation.threshold 2050
set_option maxRecDepth 4096

def threshold : Word := ⟨4548635623644201,1022⟩

theorem adjacent : Adjacent threshold (following threshold) :=
  next_adjacent (by unfold threshold Valid;decide) (by unfold threshold;decide)

theorem encoding : (threshold.e + 1)*2^52 + (threshold.m - 2^52) = 0x3ff028f5c28f5c29 ∧
    threshold.m % 2 ≠ 0 := by decide

theorem literal : units (rounded 101 100) = units threshold := by
  let p : Word := ⟨4548635623644200,1022⟩
  have adj := next_adjacent (p := p) (by unfold p Valid; decide) (by unfold p; decide)
  have h := unique_between adj (by decide)
    (nearest (show 101 ≤ 2^55 by decide) (show 0 < 100 by decide)) (by unfold p; decide) (by unfold p; decide)
  exact h.trans (by unfold p;decide)

theorem compare_iff {n d : Nat} (cap : n ≤ 2^55) (pos : 0 < d) :
    units (rounded 101 100) < units (rounded n d) ↔
    9097271247288403*d ≤ 2^53*n := by
  rw [← Nat.not_le,literal,midpoint adjacent pos (nearest cap pos)]
  have mid : units threshold + units (following threshold) =
      9097271247288403 * 2^1022 := by decide
  simp only [mid,encoding.2,and_false,or_false,Nat.not_lt]
  have shift : 2*scale = 2^53 * 2^1022 := by decide
  rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc n, shift,
    Nat.mul_comm n, Nat.mul_right_comm (2^53), Nat.mul_right_comm 9097271247288403]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

def comparison (x y : Int) :=
  decide ((x < 0 ↔ y < 0) ∧ units (rounded 101 100) <
    units (rounded (StepNear.converted x.natAbs) (StepNear.converted y.natAbs)))

theorem equivalent {x y : Int} (lo : 0 < y.natAbs)
    (cx : x.natAbs < 2^55) (cy : y.natAbs < 2^55) :
    wide x y = comparison x y := by
  unfold comparison wide
  rw [(StepNear.integral_conversion cx).1,(StepNear.integral_conversion cy).1]
  simp only [compare_iff (cast_bound cx).1 ((cast_bound cy).2.1 lo)]

theorem cache {x y : StepNear.Amount} (a : StepNear.Bounded x) (b : StepNear.Bounded y)
    (nz : y.mantissa ≠ 0) : wide x.mantissa y.mantissa = comparison x.mantissa y.mantissa :=
  equivalent (by omega) (Nat.lt_trans a.1 (by decide)) (Nat.lt_trans b.1 (by decide))

theorem exact_ratio : wide 1010000000000000 1000000000000000 = false ∧
    wide 1010000000000001 1000000000000000 = true := by decide

end XRPL.DirectIouBinary
