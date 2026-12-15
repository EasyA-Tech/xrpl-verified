import PoolSwapRound

namespace XRPL.PoolSwapScale
open PoolSwap PoolSwapTrace PoolSwapRound PoolSwapFee
open IouAmount (Scale Config Mode cap floorLog number)
open IouAmountFit (floor_bounds)
open PoolSwapExact (ceil ceil_le)

variable {s : Scale} {k : Kind} {n j r : Nat} {a y : Amount} {c : Config} {m : Mode}

def norm (s : Scale) (n : Nat) (e : Int) := lift (digits s) n (floorLog n) e

theorem narrow (p : 0 < n) (r : n < 10^digits s) : floorLog n < digits s := by
  have b := (floor_bounds p).1
  by_cases g : floorLog n < digits s
  · exact g
  · have := Nat.pow_le_pow_right (n := 10) (by decide) (Nat.le_of_not_gt g)
    omega

theorem from_cast (p : 0 < n) (r : n < 10^digits s) (e : Int) (m : Mode) :
    cast ⟨s,m⟩ (embed n e) = norm s n e :=
  cast_pow (floor_bounds p).1 (floor_bounds p).2 (narrow p r) m e

theorem cast_product (p : 0 < n) (q : 0 < j) (r : n*j < 10^digits s)
    (e f : Int) (m : Mode) :
    let cfg : Config := ⟨s,m⟩
    times cfg (cast cfg (embed n e)) (cast cfg (embed j f)) = norm s (n*j) (e+f) := by
  have r1 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n q) r
  have r2 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left j p) r
  have h := Nat.mul_pos p q
  have l := narrow h r
  have u := power (c := ⟨s,m⟩) (floor_bounds h).1 (floor_bounds h).2 l (e+f)
  let a := digits s - floorLog n
  let b := digits s - floorLog j
  have z : n*10^a*(j*10^b) = n*j*10^(a+b) := by rw [Nat.pow_add]; ac_rfl
  have o : (e-a)+(f-b) = e+f-((a+b:Nat):Int) := by omega
  dsimp only
  rw [from_cast p r1,from_cast q r2]
  simp only [times,magnitude,norm,lift,embed,LegacyMptNumber.times,
    show ∀ n : Nat, (n:Int).natAbs = n by intro n; rfl]
  dsimp only [a,b] at z o
  rw [z,o,scale_invariant h,u]
  dsimp only
  rw [scale_invariant h,u]
  rfl

theorem norm_precise (p : 0 < n) (r : n < 10^digits s) (e : Int) :
    Precise (norm s n e) := by
  have h := narrow p r
  right
  change n*10^(digits s-floorLog n) % 10 = 0
  rw [show digits s-floorLog n = digits s-floorLog n-1+1 by omega,Nat.pow_succ,
    ←Nat.mul_assoc,Nat.mul_mod_left]

theorem norm_value (_p : 0 < n) (l0 : r ≤ 200) (s : Scale) :
    units (norm s n (-↑r)) * 10^r = n * grid := by
  have l := high s
  simp only [norm,lift,embed,units,show ∀ n : Nat, (n:Int).toNat = n by intro n; rfl,
    Nat.mul_assoc,←Nat.pow_add]
  unfold grid
  congr 2
  omega

theorem exact_scale {d : Nat} (p : 0 < n) (q : 0 < j) (r : n*j < 10^digits c.scale)
    (l : d ≤ 200) (i : k ≠ .iou) (h : m = .down ∨ m = .up)
    (hit : scaleBy c k (integral n) j (-↑d) m = some y) :
    ∃ z, y = integral z ∧ z ≤ cap ∧
      (m = .down → z = n*j/10^d) ∧ (m = .up → z = ceil (n*j) (10^d)) := by
  cases c with
  | mk s mode =>
    change typed ⟨s,mode⟩ k (times ⟨s,mode⟩ (cast ⟨s,mode⟩ (embed n 0))
      (cast ⟨s,mode⟩ (embed j (-↑d)))) m = some y at hit
    change n*j < 10^digits s at r
    rw [cast_product p q r,Int.zero_add] at hit
    have g := Nat.mul_pos p q
    have high := PoolSwapFee.high s
    obtain ⟨z,rfl,mx,_⟩ := PoolSwapConvert.typed_integer i hit
    have b := directed i (norm_precise g r _) (Int.ofNat_nonneg _)
      (by dsimp [norm,lift,embed]; omega) h hit
    rw [integral_units] at b
    have a := norm_value g l s
    have D : 0 < (10:Nat)^d := Nat.pow_pos (by decide)
    refine ⟨z,rfl,mx,?_,?_⟩
    · intro u
      have v := Nat.mul_le_mul_right (10^d) (b.1 u).1
      have w := Nat.mul_lt_mul_of_pos_right (b.1 u).2 D
      rw [a,Nat.mul_right_comm] at v
      rw [a,Nat.add_mul,Nat.mul_right_comm z,Nat.mul_comm grid,←Nat.add_mul] at w
      have m1 := Nat.le_of_mul_le_mul_right v positive
      have m2 := Nat.lt_of_mul_lt_mul_right w
      exact Nat.le_antisymm ((Nat.le_div_iff_mul_le D).mpr m1)
        ((Nat.div_le_iff_le_mul D).mpr (by omega))
    · intro u
      have v := Nat.mul_le_mul_right (10^d) (b.2 u).1
      have w := Nat.mul_lt_mul_of_pos_right (b.2 u).2 D
      rw [a,Nat.mul_right_comm z] at v
      rw [Nat.add_mul,a,Nat.mul_right_comm z,Nat.mul_comm grid,←Nat.add_mul] at w
      have m1 := Nat.le_of_mul_le_mul_right v positive
      have m2 := Nat.lt_of_mul_lt_mul_right w
      apply Nat.le_antisymm _ ((ceil_le D).mpr m1)
      rw [ceil,Nat.le_div_iff_mul_le D]
      omega

theorem first (p : 0 < n) (r : n*25 < 10^digits c.scale) (i : k ≠ .iou)
    (hit : scaleBy c k (integral n) 25 (-5) .up = some y) :
    y = integral (ceil (n*25) 100000) := by
  obtain ⟨z,rfl,_,_,e⟩ := exact_scale (d := 5) p (by decide) r (by decide) i (.inr rfl) hit
  rw [e rfl]

theorem largest (p : 0 < n) (r : n*99 < 10^digits c.scale) (i : k ≠ .iou)
    (hit : scaleBy c k (integral n) 99 (-2) .down = some y) :
    y = integral (n*99/100) := by
  obtain ⟨z,rfl,_,e,_⟩ := exact_scale (d := 2) p (by decide) r (by decide) i (.inl rfl) hit
  rw [e rfl]

theorem first_positive (p : 0 < n) (r : n*25 < 10^digits c.scale) (i : k ≠ .iou)
    (hit : scaleBy c k (integral n) 25 (-5) .up = some y) :
    0 < y.mantissa ∧ y.mantissa ≤ n := by
  rw [first p r i hit]
  have z := ceil_le (n := n*25) (x := 0) (d := 100000) (by decide)
  have h := (ceil_le (n := n*25) (x := n) (d := 100000) (by decide)).mpr (by omega)
  simp only [integral]
  omega

theorem largest_lt (p : 0 < n) (r : n*99 < 10^digits c.scale) (i : k ≠ .iou)
    (hit : scaleBy c k (integral n) 99 (-2) .down = some y) :
    y.mantissa < n ∧ (0 < y.mantissa ↔ 2 ≤ n) := by
  rw [largest p r i hit]
  simp only [integral]
  omega

theorem bound (r : n < 10^digits s) : n ≤ cap := by
  rcases cases_digits s with a|a <;> rw [a] at r <;> unfold cap <;> omega

theorem norm_integral (p : 0 < n) (r : n < 10^digits c.scale) (i : k ≠ .iou)
    (hit : typed c k (norm c.scale n 0) .down = some y) : y = integral n := by
  obtain ⟨z,rfl,_,_⟩ := PoolSwapConvert.typed_integer i hit
  have high := PoolSwapFee.high c.scale
  have b := (directed i (norm_precise p r _) (Int.ofNat_nonneg _)
    (by dsimp [norm,lift,embed]; omega) (.inl rfl) hit).1 rfl
  have a := norm_value p (r := 0) (by decide) c.scale
  change units (norm c.scale n 0) * 1 = n*grid at a
  rw [Nat.mul_one] at a
  rw [integral_units,a,←Nat.succ_mul] at b
  have le := Nat.le_of_mul_le_mul_right b.1 positive
  have lt := Nat.lt_of_mul_lt_mul_right b.2
  exact congrArg integral (by omega)

theorem fib (p : 0 < n) (q : 0 < j) (r : n*j < 10^digits c.scale) (i : k ≠ .iou)
    (hit : scaleFib c k (integral n) j = some y) : y = integral (n*j) := by
  cases c with
  | mk s mode =>
    rw [scaleFib] at hit
    split at hit
    · change (if n*j > cap then none else
        typed ⟨s,mode⟩ k (cast ⟨s,mode⟩ (embed (n*j) 0)) .down) = some y at hit
      rw [if_neg (Nat.not_lt.mpr (bound r)),from_cast (Nat.mul_pos p q) r] at hit
      exact norm_integral (Nat.mul_pos p q) r i hit
    · obtain ⟨z,rfl,_,e,_⟩ := exact_scale (d := 0) p q r (by decide) i (.inl rfl) hit
      rw [e rfl,Nat.pow_zero,Nat.div_one]

end XRPL.PoolSwapScale
