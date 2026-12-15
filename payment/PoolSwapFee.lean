import PoolSwapTrace

/-! The division by 100000 in getFee is exact throughout the fee range
for every active mantissa scale. -/
namespace XRPL.PoolSwapFee
open PoolSwap PoolSwapTrace
open IouAmount (Scale Mode Config depth cap number floorLog)
open IouAmountFit (floor_bounds floor_eq fit_exact)
open IouAmountScale (round_empty round_divisible fit_scale)

def digits (s : Scale) := depth ⟨s,.up⟩

def embed (n : Nat) (e : Int) : Amount := ⟨n,e⟩

def lift (d n k : Nat) (e : Int) : Amount :=
  embed (n*10^(d-k)) (e - (↑(d-k) : Int))

variable {k n t : Nat} {s : Scale} {c : Config}

theorem depth_eq (s : Scale) (m : Mode) : depth ⟨s,m⟩ = digits s := rfl

theorem cases_digits (s : Scale) : digits s = 15 ∨ digits s = 18 := by cases s <;> decide

theorem low (s : Scale) : 15 ≤ digits s := by have := cases_digits s; omega

theorem high (s : Scale) : digits s ≤ 18 := by have := cases_digits s; omega

theorem exact (c : Config) (lo : 10^depth c ≤ n) (hi : n < 10^(depth c + 1))
    (div : n % 10 = 0) (e : Int) : number c false n e false = (n,e) := by
  rcases cases_digits c.scale with h|h
  · change depth c = 15 at h
    have p : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
    have q : n ≤ cap := by rw [h] at hi; unfold cap; omega
    have t : ¬n > (if IouAmount.corrected c then cap+3 else cap) := by split <;> omega
    simp only [number,if_neg (Nat.ne_of_gt p),fit_exact lo hi,if_neg t,round_empty _ _ _ q,
      IouAmount.recover,if_neg (Nat.not_lt.mpr lo)]
  · change depth c = 18 at h
    rw [h] at lo hi
    exact round_divisible false e lo hi div h

theorem scale_invariant (p : 0 < n) (j : Nat) (e : Int) (c : Config) :
    number c false (n*10^j) (e - j) false = number c false n e false := by
  have u := Nat.ne_of_gt (Nat.mul_pos p (Nat.pow_pos (a := 10) (n := j) (by decide)))
  simp only [number,if_neg (Nat.ne_of_gt p),if_neg u,fit_scale p]

theorem power (lo : 10^k ≤ n) (hi : n < 10^(k+1)) (kd : k < depth c) (e : Int) :
    number c false n e false =
      (n*10^(depth c-k), e - (↑(depth c-k) : Int)) := by
  have p := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  have v := Nat.mul_le_mul_right (10^(depth c-k)) lo
  have w := Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (a := 10) (n := depth c-k) (by decide))
  rw [←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt kd)] at v
  rw [←Nat.pow_add,show k+1+(depth c-k) = depth c+1 by omega] at w
  rw [←scale_invariant p (depth c-k) e c]
  exact exact c v w (by
    rw [show depth c-k = (depth c-k-1)+1 by omega,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod_left]) _

theorem cast_pow (lo : 10^k ≤ n) (hi : n < 10^(k+1))
    (kd : k < digits s) (m : Mode) (e : Int) :
    cast ⟨s,m⟩ (embed n e) = lift (digits s) n k e := by
  have h := power (c := ⟨s,m⟩) lo hi kd e
  change wrap (number ⟨s,m⟩ (decide ((n:Int) < 0)) n e false) (decide ((n:Int) < 0)) = _
  rw [show decide ((n:Int) < 0) = false by simp only [decide_eq_false_iff_not]; omega,h]
  rfl

theorem multiply_pow (n k d : Nat) (h : k ≤ d) (v : k ≤ 17) :
    n * 10^(d-k) * 10^17 = n * 10^(17-k) * 10^d := by
  rw [Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
  congr 2
  omega

theorem divisor (s : Scale) :
    cast ⟨s,.up⟩ (integral 100000) = embed (10^digits s) (5-(digits s : Int)) := by
  cases s <;> decide +kernel

theorem fee_eq (lo : 10^k ≤ t) (hi : t < 10^(k+1)) (lim : k ≤ 3) (s : Scale) :
    fee s t = lift (digits s) t k (-5) := by
  have kd : k < digits s := by have := low s; omega
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  have h := multiply_pow t k (digits s) (Nat.le_of_lt kd) (by omega)
  have b : 0 < (10:Nat)^digits s := Nat.pow_pos (by decide)
  have z : t * 10^(digits s-k)*10^17 % 10^digits s = 0 := by rw [h,Nat.mul_mod_left]
  have d : t * 10^(digits s-k)*10^17 / 10^digits s = t*10^(17-k) := by rw [h,Nat.mul_div_cancel _ b]
  simp only [fee]
  rw [divisor,show integral t = embed t 0 by rfl,cast_pow lo hi kd]
  have e : (0:Int) - (↑(digits s-k) : Int) - (5 - (digits s : Int)) - 17 =
      -5 - (↑(17-k):Int) := by omega
  simp only [divided,magnitude,LegacyMptNumber.divided,lift,embed,show ∀ n : Nat, (n:Int).natAbs = n by intro n; rfl,
    z,d,bne_self_eq_false,Bool.and_false,Bool.false_and,Bool.false_eq_true,if_false,e,
    scale_invariant pos,power (c := ⟨s,.up⟩) lo hi kd,depth_eq]
  rfl

end XRPL.PoolSwapFee
