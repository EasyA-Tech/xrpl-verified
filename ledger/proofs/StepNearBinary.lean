import StepNearGrid

/-! Construct the correctly rounded value of n/d. The input range below
is deliberately wider than the normalized nonnegative IOU range. -/
namespace XRPL.StepNearBinary
open StepNearGrid
set_option exponentiation.threshold 2050
set_option maxRecDepth 4096

def scale : Nat := 2^1074

def bottom (x : Nat) : Word :=
  let e := x.log2 - 52
  ⟨x / 2^e, e⟩

def rounded (n d : Nat) : Word :=
  let p := bottom (n*scale / d)
  choose (n*scale) d p (following p)

theorem bottom_bound (x : Nat) : (bottom x).m < 2^53 ∧
    ((bottom x).e = 0 ∨ 2^52 ≤ (bottom x).m) := by
  simp only [bottom]
  constructor
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := x)) (Nat.pow_le_pow_right (by decide) (by omega))
  · by_cases h : x.log2 ≤ 52
    · left
      omega
    right
    have nz : x ≠ 0 := by
      intro eq
      subst x
      rw [Nat.log2_zero] at h
      omega
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.add_sub_of_le (Nat.le_of_not_ge h)]
    exact Nat.log2_self_le nz

theorem bottom_bracket (x : Nat) : units (bottom x) ≤ x ∧ x < units (following (bottom x)) := by
  rw [next_value]
  simp only [units, bottom]
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp
    (Nat.lt_succ_self _)⟩

variable {n d : Nat}

theorem bottom_shift (cap : n ≤ 2^55) :
    (bottom (n*scale / d)).e ≤ 1077 := by
  have b : n*scale/d ≤ 2^1129 := calc
    n*scale/d ≤ n*scale := Nat.div_le_self _ _
    _ ≤ 2^55 * 2^1074 := Nat.mul_le_mul_right scale cap
    _ = _ := (Nat.pow_add 2 55 1074).symm
  let x := n*scale / d
  change x.log2 - 52 ≤ 1077
  by_cases h : x = 0
  · rw [h, Nat.log2_zero]
    decide
  have lt : x.log2 < 1130 := (Nat.log2_lt h).mpr (Nat.lt_of_le_of_lt b (by decide))
  omega

theorem bracket (cap : n ≤ 2^55) (pos : 0 < d) :
    let p := bottom (n*scale / d)
    Adjacent p (following p) ∧ units p*d ≤ n*scale ∧ n*scale < units (following p)*d := by
  obtain ⟨a,b⟩ := bottom_bound (n*scale / d)
  obtain ⟨lo,hi⟩ := bottom_bracket (n*scale / d)
  have e := bottom_shift (d := d) cap
  exact ⟨next_adjacent ⟨a,b,by omega⟩ (by omega),
    (Nat.le_div_iff_mul_le pos).mp lo,(Nat.div_lt_iff_lt_mul pos).mp hi⟩

theorem nearest (cap : n ≤ 2^55) (pos : 0 < d) :
    Nearest (n*scale) d (rounded n d) := by
  obtain ⟨adj,a,b⟩ := bracket cap pos
  exact choose_nearest adj pos a (Nat.le_of_lt b)

theorem unique (cap : n ≤ 2^55) (pos : 0 < d) {x : Word} (h : Nearest (n*scale) d x) :
    units x = units (rounded n d) := by
  obtain ⟨adj,a,b⟩ := bracket cap pos
  exact unique_between adj pos h a (Nat.le_of_lt b)

theorem integer_small (h : n < 2^53) : units (rounded n 1) = n*scale := by
  have h' : n*scale < 2^1127 := calc
    n*scale < 2^53 * 2^1074 := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
    _ = _ := (Nat.pow_add 2 53 1074).symm
  have e : (n*scale).log2 - 52 ≤ 1074 := by
    by_cases z : n*scale = 0
    · rw [z,Nat.log2_zero]
      decide
    have b := (Nat.log2_lt z).mpr h'
    omega
  have eq : units (bottom (n*scale)) = n * scale :=
    Nat.div_mul_cancel (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 e) n)
  have hi := (bottom_bracket (n*scale)).2
  simp only [rounded, Nat.div_one, choose, Nat.mul_one, eq, if_pos (Or.inl
    (show 2*(n*scale) < n*scale + units (following (bottom (n*scale))) by omega))]

def cast (n : Nat) : Nat :=
  if n < 2^53 then n
  else if n < 2^54 then (if n%4 = 3 then n+1 else n-n%2)
  else n-n%4 + (if n%4 = 3 ∨ n%8 = 6 then 4 else 0)

theorem integer_large (lo : 2^53 ≤ n) (hi : n < 2^54) :
    units (rounded n 1) = cast n * scale := by
  let p : Word := ⟨n/2,1075⟩
  have adj := next_adjacent (p := p) (by simp only [p,Valid]; omega) (by change 1075 < 2045; decide)
  have r := nearest (n := n) (by omega) (show 0 < 1 by decide)
  have u : units p = (n/2) * 2^1075 := rfl
  have v : units (following p) = (n/2+1) * 2^1075 := next_value _
  have mid := unique_between adj (by decide) r
    (by rw [u, Nat.mul_one, scale]; omega) (by rw [v,Nat.mul_one, scale]; omega)
  rw [mid]
  simp only [choose, u, v, cast, Nat.mul_one, scale, show p.m = n/2 by rfl]
  rw [if_neg (Nat.not_lt_of_ge lo),if_pos hi]
  split <;> simp only [u,v] <;> split <;> omega

theorem integer_wide (lo : 2^54 ≤ n) (hi : n < 2^55) :
    units (rounded n 1) = cast n * scale := by
  let p : Word := ⟨n/4,1076⟩
  have adj := next_adjacent (p := p) (by simp only [p,Valid]; omega) (by change 1076 < 2045; decide)
  have r := nearest (Nat.le_of_lt hi) (show 0 < 1 by decide)
  have u : units p = (n/4) * 2^1076 := rfl
  have v : units (following p) = (n/4+1) * 2^1076 := next_value _
  have mid := unique_between adj (by decide) r
    (by rw [u, Nat.mul_one, scale]; omega) (by rw [v,Nat.mul_one, scale]; omega)
  rw [mid]
  simp only [choose, u, v, cast, Nat.mul_one, scale, show p.m = n/4 by rfl]
  rw [if_neg (show ¬ n < 2^53 by omega), if_neg (Nat.not_lt_of_ge lo)]
  split <;> simp only [u,v] <;> split <;> omega

theorem conversion (hi : n < 2^55) : units (rounded n 1) = cast n * scale := by
  by_cases lo : n < 2^53
  · rw [integer_small lo, cast, if_pos lo]
  by_cases b : n < 2^54
  · exact integer_large (by omega) b
  exact integer_wide (by omega) hi

/-- Stored exponent 1013, 52-bit fraction 0x0624dd2f1a9fc. -/
def tolerance : Word := ⟨4611686018427388,1012⟩

theorem tolerance_grid : Adjacent tolerance (following tolerance) :=
  next_adjacent (by unfold tolerance Valid; decide) (by unfold tolerance; decide)

theorem literal : units (rounded 1 1000) = units tolerance := by
  let p : Word := ⟨4611686018427387,1012⟩
  have adj := next_adjacent (p := p) (by unfold p Valid; decide) (by unfold p; decide)
  have h := unique_between adj (by decide)
    (nearest (show 1 ≤ 2^55 by decide) (show 0 < 1000 by decide)) (by unfold p; decide) (by unfold p; decide)
  exact h.trans (by unfold p; decide)

theorem tolerance_encoding :
    (tolerance.e + 1) * 2^52 + (tolerance.m - 2^52) = 0x3f50624dd2f1a9fc ∧
    tolerance.m % 2 = 0 := by decide

theorem compare_iff (cap : n ≤ 2^55) (pos : 0 < d) :
    units (rounded n d) ≤ units (rounded 1 1000) ↔
    2^63 * n ≤ 9223372036854777 * d := by
  rw [literal,midpoint tolerance_grid pos (nearest cap pos)]
  have even := tolerance_encoding.2
  have mid : units tolerance + units (following tolerance) =
      9223372036854777 * 2^1012 := by decide
  rw [mid, and_iff_left even, ← Nat.le_iff_lt_or_eq]
  have shift : 2 * scale = 2^63 * 2^1012 := by decide
  rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc n, shift,
    Nat.mul_comm n, Nat.mul_right_comm (2^63), Nat.mul_right_comm 9223372036854777]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

theorem cast_bound (cap : n < 2^55) :
    cast n ≤ 2^55 ∧ (0 < n → 0 < cast n) ∧ n ≤ cast n+2 ∧ cast n ≤ n+2 := by
  unfold cast
  repeat' first | split | omega

theorem cast_mono (le : n ≤ d) : cast n ≤ cast d := by
  unfold cast
  repeat' first | split | omega

end XRPL.StepNearBinary
