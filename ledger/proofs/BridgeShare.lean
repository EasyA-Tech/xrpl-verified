import BridgeReward

/-! Nonnegative XRP divided among at most 257 witnesses, with
    fixXChainRewardRounding. Integers denote drops. Offset is the
    number of decimal places, the negative of STAmount's exponent. -/
namespace XRPL.BridgeShare

def shift : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,n => if n < 10^15 then shift fuel (n*10) + 1 else 0

def places (n : Nat) := shift 15 n
def mantissa (n : Nat) := n * 10^(places n)
def offset (n d : Nat) := places n + 17 - places d
def product (n : Nat) := mantissa n * 10^17
def quotient (n d : Nat) := product n / mantissa d

def drop : Nat → Nat → Nat
  | 0,m => m
  | k+1,m => drop k (m/10)

/-- Downward conversion of a positive-sign unchecked Number. -/
def native (m k : Nat) : Nat :=
  if m = 0 ∨ 20 ≤ k then 0
  else if 2^63-1 < m then drop (k-1) (m/10)
  else drop k m

def part (mptV2 : Bool) (n d : Nat) : Nat :=
  if d = 0 ∨ n = 0 then 0 else
  let q := quotient n d
  let k := offset n d
  if mptV2 && decide (2^63-1-5 < q) then native (q/10+5) (k-1)
  else native (q+5) k

variable {n d k m : Nat}

theorem shift_bound (fuel n : Nat) : shift fuel n ≤ fuel := by
  induction fuel generalizing n with
  | zero => simp [shift]
  | succ f ih =>
    simp only [shift]
    split
    · exact Nat.succ_le_succ (ih _)
    exact Nat.zero_le _

theorem rescale (n s : Nat) : n * 10^(s+1) = n*10 * 10^s := by
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm]

theorem enough {fuel n : Nat} (ok : 10^15 ≤ n * 10^fuel) :
    10^15 ≤ n * 10^(shift fuel n) := by
  induction fuel generalizing n with
  | zero => exact ok
  | succ f ih =>
    rw [shift]
    split
    · rw [rescale]
      rw [rescale] at ok
      exact ih ok
    simp_all

theorem within {cap : Nat} (large : 10^16 ≤ cap) (fuel n : Nat) (small : n ≤ cap) :
    n * 10^(shift fuel n) ≤ cap := by
  induction fuel generalizing n with
  | zero => simpa [shift]
  | succ f ih =>
    rw [shift]
    split
    · rw [rescale]
      exact ih _ (by omega)
    simpa

theorem low (pos : 0 < n) : 10^15 ≤ mantissa n :=
  enough (by omega)

theorem high (size : n ≤ 10^17) : mantissa n ≤ 10^17 :=
  within (by decide) 15 n size

theorem below (size : d ≤ 257) : mantissa d ≤ 10^16 :=
  within (cap := 10^16) (by decide) 15 d (by omega)

theorem digits (pos : 0 < d) (size : d ≤ 257) : 13 ≤ places d := by
  by_cases h : 13 ≤ places d
  · exact h
  have lowD := low pos
  have lowPower := Nat.pow_le_pow_right (n := 10) (by decide)
    (show places d ≤ 12 by omega)
  have upper := Nat.mul_le_mul_left d lowPower
  unfold mantissa at lowD
  omega

theorem range (n : Nat) (pos : 0 < d) (size : d ≤ 257) :
    2 ≤ offset n d ∧ offset n d ≤ 19 := by
  have nn : places n ≤ 15 := shift_bound _ _
  have dd : places d ≤ 15 := shift_bound _ _
  have lo := digits pos size
  unfold offset
  omega

theorem prod_bound (size : n ≤ 10^17) :
    product n ≤ 10^34 ∧ product n < 2^128 := by
  have h := Nat.mul_le_mul_right (10^17) (high size)
  unfold product; omega

theorem width (size : n ≤ 10^17) (pos : 0 < d) :
    quotient n d ≤ 10^19 ∧ quotient n d + 5 < 2^64 := by
  have ml := Nat.mul_le_mul_left (quotient n d) (low pos)
  have p := Nat.div_mul_le_self (product n) (mantissa d)
  have b := prod_bound size
  unfold quotient at *
  omega

theorem large_quotient (size : n ≤ 10^17) (big : 2^63-1-5 < quotient n d) :
    mantissa d < 2*10^15 := by
  have ml := Nat.mul_le_mul_right (mantissa d) (Nat.succ_le_of_lt big)
  have p := Nat.div_mul_le_self (product n) (mantissa d)
  have b := prod_bound size
  unfold quotient at *
  omega

theorem quotient_eq (n d : Nat) : quotient n d = (n * 10^(offset n d)) / d := by
  have bound : places d ≤ 15 := shift_bound _ _
  have h : offset n d + places d = places n + 17 := by unfold offset; omega
  rw [← Nat.mul_div_mul_right (n * 10^(offset n d)) d
      (Nat.pow_pos (n := places d) (by decide : 0 < 10)),Nat.mul_assoc,← Nat.pow_add,h,
      Nat.pow_add,← Nat.mul_assoc]
  rfl

theorem shrunk (pos : 0 < d) (size : d ≤ 257) (n : Nat) :
    quotient n d / 10 = n * 10^(offset n d-1) / d := by
  have k := range n pos size
  have scale : 10^(offset n d) = 10^(offset n d-1) * 10 := by
    rw [← Nat.pow_succ,show (offset n d-1).succ = offset n d by omega]
  rw [quotient_eq,scale,← Nat.mul_assoc,Nat.div_div_eq_div_mul]
  exact Nat.mul_div_mul_right _ _ (by decide)

theorem margin (size : d ≤ 257) (n : Nat) : 5 * d < 10^(offset n d) := by
  have bound : places d ≤ 15 := shift_bound _ _
  have h : offset n d + places d = places n + 17 := by unfold offset; omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^(places d))
  rw [Nat.mul_assoc,← Nat.pow_add,h,Nat.pow_add]
  have lo : 0 < 10^(places n) := Nat.pow_pos (by decide)
  have highD := below size
  unfold mantissa at highD
  omega

theorem margin_shrunk (size : n ≤ 10^17) (big : 2^63-1-5 < quotient n d) :
    5 * d < 10^(offset n d-1) := by
  have bound : places d ≤ 15 := shift_bound _ _
  have h : offset n d - 1 + places d = places n + 16 := by unfold offset; omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^(places d))
  rw [Nat.mul_assoc,← Nat.pow_add,h,Nat.pow_add]
  have lo : 0 < 10^(places n) := Nat.pow_pos (by decide)
  have highD := large_quotient size big
  unfold mantissa at highD
  omega

theorem dropping (k m : Nat) : drop k m = m / 10^k := by
  induction k generalizing m with
  | zero => simp [drop]
  | succ k ih =>
    rw [drop,ih,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 10]

theorem native_eq (m : Nat) (lo : 0 < k) (hi : k ≤ 19) :
    native m k = m / 10^k := by
  rw [native]
  split
  · rename_i h
    have zero : m = 0 := by omega
    simp [zero]
  split
  · rw [dropping,Nat.div_div_eq_div_mul,Nat.mul_comm 10,← Nat.pow_succ,
        show (k-1).succ = k by omega]
  exact dropping ..

theorem nudge (n : Nat) (pos : 0 < d) (slack : 5*d < m) :
    (n*m / d + 5) / m = n / d := by
  have md : 0 < m := by omega
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_trans _ (Nat.le_add_right _ 5)
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self n d)
  have bound : n+1 ≤ (n/d+1) * d := by
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have inc := Nat.mul_le_mul_right m bound
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_right_comm (n/d+1)] at inc
  have lo := Nat.div_mul_le_self (n*m) d
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [Nat.add_mul]
  omega

theorem downward (mptV2 : Bool) (size : n ≤ 10^17) (count : d ≤ 257) :
    part mptV2 n d = n/d := by
  rw [part]
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp
  rename_i valid
  have pos : 0 < d := by omega
  have k := range n pos count
  dsimp only
  split
  · rename_i test
    have big : 2^63-1-5 < quotient n d := of_decide_eq_true (Bool.and_eq_true_iff.mp test).2
    rw [native_eq _ (by omega) (by omega),shrunk pos count]
    exact nudge _ pos (margin_shrunk size big)
  rw [native_eq _ (by omega) k.2,quotient_eq]
  exact nudge _ pos (margin count n)

theorem share_bound (mptV2 : Bool) (size : n ≤ 10^17) (count : d ≤ 257) :
    part mptV2 n d ≤ 10^17 ∧ part mptV2 n d * d ≤ n := by
  rw [downward _ size count]
  exact ⟨Nat.le_trans (Nat.div_le_self ..) size,Nat.div_mul_le_self ..⟩

theorem budget (e : BridgeTransfer.Env) (s : BridgeTransfer.Accounts) (payer : Nat)
    (mptV2 : Bool) (size : n ≤ 10^17) {as : List Nat} (count : as.length ≤ 257) :
    let share : Int := part mptV2 n as.length
    BridgeReward.distributed share (BridgeReward.run e s payer share as).events ≤ n := by
  exact BridgeReward.floor_budget e s payer n as
    (congrArg Int.ofNat (downward mptV2 size count))

theorem final_status (e : BridgeTransfer.Env) (s : BridgeTransfer.Accounts) (payer : Nat)
    (mptV2 : Bool) (size : n ≤ 10^17) {as : List Nat} (count : as.length ≤ 257) :
    let share : Int := part mptV2 n as.length
    BridgeReward.pay e s payer n share as = BridgeReward.run e s payer share as := by
  have h := budget e s payer mptV2 size count
  cases as with
  | nil => rfl
  | cons a as =>
    simp only [BridgeReward.pay,BridgeReward.finish,List.isEmpty_cons,Bool.false_eq_true,if_false]
    split
    · rfl
    exact if_neg (Int.not_lt.mpr h)

def divide (mptV2 : Bool) (pool : Int) (count : Nat) : Int :=
  part mptV2 pool.toNat count

theorem divide_eq (mptV2 : Bool) {pool : Int}
    (lo : 0 ≤ pool) (hi : pool ≤ 10^17) (count : d ≤ 257) :
    divide mptV2 pool d = pool / d := by
  unfold divide
  rw [downward _ (by omega) count,Int.ofNat_ediv,Int.toNat_of_nonneg lo]

theorem safe (mptV2 : Bool) {pool : Int}
    (lo : 0 ≤ pool) (hi : pool ≤ 10^17) (count : d ≤ 257) :
    0 ≤ divide mptV2 pool d ∧ divide mptV2 pool d * d ≤ pool := by
  refine ⟨Int.ofNat_nonneg _,?_⟩
  unfold divide
  rw [← Int.natCast_mul]
  have h := (share_bound mptV2 (n := pool.toNat) (by omega) count).2
  omega
end XRPL.BridgeShare
