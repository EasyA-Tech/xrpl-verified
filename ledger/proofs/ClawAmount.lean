import Std

/-! Comparable nonnative IOUs and unsigned MPT arithmetic used in
    ValidClawback. IOU subtraction is parameterized by the rounded result. -/
namespace XRPL.ClawAmount

structure Decimal where
  negative : Bool := false
  mantissa : (BitVec 64) := 0
  exponent : Int := -100
  deriving DecidableEq, Repr

def Canonical (x : Decimal) : Prop :=
  x = {} ∨ (10^15 ≤ x.mantissa.toNat ∧ x.mantissa.toNat < 10^16 ∧
    -96 ≤ x.exponent ∧ x.exponent ≤ 80)

def mag (x : Decimal) := x.mantissa.toNat * 10^(x.exponent + 96).toNat

def units (x : Decimal) : Int := if x.negative then -(mag x : Int) else mag x

def negate (x : Decimal) : Decimal :=
  if x.mantissa == 0 then x else {x with negative := !x.negative}

def signum (x : Decimal) : Int :=
  if x.mantissa == 0 then 0 else if x.negative then -1 else 1

def less (x y : Decimal) : Bool :=
  if x.negative != y.negative then x.negative
  else if x.mantissa == 0 then !y.negative && y.mantissa != 0
  else if y.mantissa == 0 then false
  else if x.exponent > y.exponent then x.negative
  else if x.exponent < y.exponent then !x.negative
  else if x.mantissa > y.mantissa then x.negative
  else if x.mantissa < y.mantissa then !x.negative
  else false

def minimum (x y : Decimal) := if less y x then y else x

abbrev Subtract := Decimal → Decimal → Decimal

def iou (sub : Subtract) (b a q : Decimal) :=
  if signum q ≤ 0 then false
  else if less b a || a != sub b (minimum b q) then false
  else true

def minimum64 (b n : BitVec 64) := if n < b then n else b

def token (b a n : (BitVec 64)) (neg : Bool) :=
  if neg || n == 0 then false
  else if decide (a > b) || b - a != minimum64 b n then false
  else true

variable {b a n : (BitVec 64)} {neg : Bool} {x y q : Decimal} {sub : Subtract}

theorem min_nat (b n : (BitVec 64)) : (minimum64 b n).toNat = min b.toNat n.toNat := by
  unfold minimum64
  simp only [BitVec.lt_def]
  split <;> omega

theorem safe_difference (h : a ≤ b) :
    b - a = minimum64 b n ↔ a.toNat = b.toNat - n.toNat := by
  rw [BitVec.toNat_eq,BitVec.toNat_sub_of_le h,min_nat]
  rw [BitVec.le_def] at h
  omega

theorem token_iff :
    token b a n neg = true ↔ neg = false ∧ n ≠ 0 ∧ a.toNat = b.toNat - n.toNat := by
  have test : token b a n neg = true ↔ neg = false ∧ n ≠ 0 ∧ a ≤ b ∧ b - a = minimum64 b n := by
    simp [token,and_assoc]
  rw [test]
  constructor
  · exact fun h => ⟨h.1,h.2.1,(safe_difference h.2.2.1).mp h.2.2.2⟩
  rintro ⟨sign,nz,eq⟩
  have safe : a ≤ b := BitVec.le_def.mpr (by omega)
  exact ⟨sign,nz,safe,(safe_difference safe).mpr eq⟩

theorem exact_debit (ok : token b a n neg = true) :
    a ≤ b ∧ a.toNat + min b.toNat n.toNat = b.toNat ∧
      (a = 0 ↔ b ≤ n) ∧ (a < b ↔ b ≠ 0) := by
  obtain ⟨_,pos,eq⟩ := token_iff.mp ok
  simp only [BitVec.le_def,BitVec.lt_def,Ne,BitVec.toNat_eq,show (0 : BitVec 64).toNat = 0 from rfl] at pos ⊢
  omega

theorem monotone (b a n c m : (BitVec 64)) (x : token b a n false = true)
    (y : token b c m false = true) (order : n ≤ m) : c ≤ a := by
  rw [token_iff] at x y
  rw [BitVec.le_def] at order ⊢
  omega

theorem mag_zero : mag x = 0 ↔ x.mantissa = 0 := by
  simp [mag,BitVec.toNat_eq,Nat.mul_eq_zero,Nat.pow_pos]
  intro no
  have nz : 0 < 10^(x.exponent+96).toNat := Nat.pow_pos (by decide)
  omega

theorem sign_exact (x : Decimal) :
    (signum x < 0 ↔ units x < 0) ∧ (0 < signum x ↔ 0 < units x) := by
  by_cases zero : x.mantissa = 0#64
  · simp [signum,zero,units,mag_zero.mpr zero]
  have nz := mt mag_zero.mp zero
  cases s : x.negative <;> simp [signum,zero,units,s] <;> omega

theorem negate_units (x : Decimal) : units (negate x) = -units x := by
  by_cases zero : x.mantissa = 0#64
  · simp [negate,zero,units,mag_zero.mpr zero]
  cases s : x.negative <;> simp [negate,zero,units,s,mag]

theorem negate_canonical (h : Canonical x) : Canonical (negate x) := by
  rcases h with rfl|h
  · exact .inl rfl
  right
  unfold negate
  split <;> exact h

theorem zero_exact (h : Canonical x) (zero : x.mantissa = 0#64) : x = {} := by
  rcases h with h|h
  · exact h
  rw [zero] at h
  simp at h

theorem positive_digits (h : Canonical x) (nz : x.mantissa ≠ 0) :
    10^15 ≤ x.mantissa.toNat ∧ x.mantissa.toNat < 10^16 ∧
    -96 ≤ x.exponent ∧ x.exponent ≤ 80 := h.resolve_left (fun eq => nz (eq ▸ rfl))

theorem exponent_order (hx : Canonical x) (hy : Canonical y)
    (nx : x.mantissa ≠ 0) (ny : y.mantissa ≠ 0)
    (lessExp : x.exponent < y.exponent) : mag x < mag y := by
  have first := positive_digits hx nx
  have second := positive_digits hy ny
  have gap : (x.exponent+96).toNat+1 ≤ (y.exponent+96).toNat := by omega
  have lower := Nat.pow_le_pow_right (n := 10) (by decide) gap
  have bigger := Nat.mul_le_mul_left (10^15) lower
  rw [Nat.pow_succ 10 (x.exponent+96).toNat,Nat.mul_comm (10^(x.exponent+96).toNat) 10,← Nat.mul_assoc] at bigger
  have step := Nat.mul_lt_mul_of_pos_right first.2.1
    (Nat.pow_pos (n := (x.exponent + 96).toNat) (by decide : 0 < 10))
  exact Nat.lt_of_lt_of_le step (Nat.le_trans bigger
    (Nat.mul_le_mul_right _ second.1))

theorem mag_order (hx : Canonical x) (hy : Canonical y)
    (nx : x.mantissa ≠ 0) (ny : y.mantissa ≠ 0) :
    mag x < mag y ↔ x.exponent < y.exponent ∨
      x.exponent = y.exponent ∧ x.mantissa < y.mantissa := by
  by_cases p : x.exponent < y.exponent
  · exact iff_of_true (exponent_order hx hy nx ny p) (.inl p)
  by_cases r : y.exponent < x.exponent
  · have larger := exponent_order hy hx ny nx r
    exact iff_of_false (by omega) (by omega)
  have eq : x.exponent = y.exponent := by omega
  simp only [mag,eq,Int.lt_irrefl,false_or,true_and,BitVec.lt_def]
  have nz : 0 < 10^(y.exponent+96).toNat := Nat.pow_pos (by decide)
  exact Nat.mul_lt_mul_right nz

theorem less_iff (hx : Canonical x) (hy : Canonical y) :
    less x y = true ↔ units x < units y := by
  by_cases nx : x.mantissa = 0#64
  · have zero := zero_exact hx nx
    subst x
    by_cases ny : y.mantissa = 0#64
    · have zy := zero_exact hy ny
      subst y
      decide
    have pos := mt mag_zero.mp ny
    have empty : mag {} = 0 := rfl
    have empty2 : mag {mantissa := 0#64} = 0 := rfl
    cases sy : y.negative <;> simp [less,units,sy,ny,empty,empty2] <;> omega
  by_cases ny : y.mantissa = 0#64
  · have zero := zero_exact hy ny
    subst y
    have pos := mt mag_zero.mp nx
    have empty : mag {} = 0 := rfl
    have empty2 : mag {mantissa := 0#64} = 0 := rfl
    cases sx : x.negative <;> simp [less,units,sx,nx,empty,empty2] <;> omega
  have order := mag_order hx hy nx ny
  have reverse := mag_order hy hx ny nx
  have px := mt mag_zero.mp nx
  have py := mt mag_zero.mp ny
  cases sx : x.negative <;> cases sy : y.negative <;>
    simp [less,units,sx,sy,nx,ny,BitVec.lt_def] at * <;> omega

theorem minimum_exact (hx : Canonical x) (hy : Canonical y) :
    units (minimum x y) = min (units x) (units y) := by
  have test := less_iff hy hx
  simp only [minimum,test]
  split <;> omega

theorem iou_iff : iou sub x y q = true ↔
    0 < units q ∧ less x y = false ∧ y = sub x (minimum x q) := by
  simp [iou,(sign_exact q).2,and_assoc]

theorem iou_exact (hx : Canonical x) (hy : Canonical y) (hq : Canonical q)
    (ok : iou sub x y q = true) :
    0 < units q ∧ units y ≤ units x ∧ y = sub x (minimum x q) ∧
      units (minimum x q) = min (units x) (units q) := by
  obtain ⟨pos,limit,eq⟩ := iou_iff.mp ok
  exact ⟨pos,Int.not_lt.mp (by simp [← less_iff hx hy,limit]),eq,minimum_exact hx hq⟩

theorem full_iou (hx : Canonical x) (hq : Canonical q) (ok : iou sub x y q = true)
    (high : units x ≤ units q) (cancel : sub x x = {}) : y = {} := by
  have ge := mt (less_iff hq hx).mp (Int.not_lt.mpr high)
  rw [(iou_iff.mp ok).2.2,minimum,if_neg ge,cancel]

end XRPL.ClawAmount
