import CrossingAmounts

/-! Scaled mantissa arithmetic for nonnegative crossing amounts. Each
    divisor must be positive. The legacy integral rule drops all but the
    tenths digit before the final increment. -/
namespace XRPL.CrossingRound
open Crossing
open OfferCreate (Amount Asset)
open OfferRate (Raw)
variable {x y d : Nat} {a b : Raw} {up : Bool}

def rounded (n d : Nat) (up : Bool) := (n + if up then d-1 else 0) / d

def muldiv (x y d : Nat) (up : Bool) : Option Nat :=
  let q := rounded (x*y) d up
  if q < 2^64 then some q else none

def digits (a : Raw) (steps : Nat) : Raw :=
  ⟨a.m / 10^steps,a.e + steps⟩

def shift (a : Raw) (steps : Nat) : Raw :=
  ⟨a.m * 10^steps,a.e - steps⟩

def product (a b : Raw) (up : Bool) : Option Raw :=
  (muldiv a.m b.m (10^14) up).map fun n => ⟨n,a.e+b.e+14⟩

def quotient (a b : Raw) (up : Bool) : Option Raw :=
  (muldiv a.m (10^17) b.m up).map fun n => ⟨n,a.e-b.e-17⟩

def integral (a : Raw) : Raw :=
  if a.e < 0 then
    let loops := (-a.e-1).toNat
    let n := (digits a loops).m
    ⟨(n + if 2 ≤ loops then 9 else 10)/10,0⟩
  else a

def high := 10^16-1

def iou (a : Raw) : Raw :=
  if a.m ≤ high then a else
  let loops := if a.m ≤ 10*high then 0 else if a.m/10 ≤ 10*high then 1
    else if a.m/100 ≤ 10*high then 2 else 3
  let x := digits a loops
  ⟨(x.m+9)/10,x.e+1⟩

def canonical (asset : Asset) (a : Raw) :=
  if asset.native || asset.token then integral a else iou a

theorem upper (x y : Nat) (valid : d > 0) : rounded x d true ≤ y ↔ x ≤ y*d := by
  simp only [rounded,if_true,Nat.div_le_iff_le_mul valid]
  omega

theorem lower (x y : Nat) (valid : d > 0) : y ≤ rounded x d false ↔ y*d ≤ x := by
  simp [rounded,Nat.le_div_iff_mul_le valid]

theorem ceiling (x : Nat) (valid : d > 0) :
    x ≤ rounded x d true * d ∧ rounded x d true * d < x+d := by
  have h := Nat.mul_div_le (x+(d-1)) d
  rw [Nat.mul_comm] at h
  refine ⟨(upper _ _ valid).mp (Nat.le_refl _),?_⟩
  simp only [rounded,if_true]
  omega

theorem floor (x : Nat) (valid : d > 0) :
    rounded x d false * d ≤ x ∧ x < rounded x d false * d + d := by
  have h := Nat.mod_add_div x d
  have bound := Nat.mod_lt x valid
  rw [Nat.mul_comm] at h
  simp [rounded]
  omega

theorem intermediate (hx : x < 2^64) (hy : y < 2^64) (hd : d < 2^64) :
    x*y + (if up then d-1 else 0) < 2^128 := by
  have z := Nat.mul_le_mul (show x ≤ 2^64-1 by omega) (show y ≤ 2^64-1 by omega)
  split <;> omega

theorem overflow : muldiv x y d up = none ↔ 2^64 ≤ rounded (x*y) d up := by
  simp [muldiv,Nat.not_lt]

theorem overflow_up (positive : d > 0) :
    muldiv x y d true = none ↔ (2^64-1)*d < x*y := by
  rw [overflow]
  have h := upper (x*y) (2^64-1) positive
  omega

theorem overflow_down (positive : d > 0) :
    muldiv x y d false = none ↔ 2^64*d ≤ x*y := by
  rw [overflow,lower _ _ positive]

theorem product_safe (ha : OfferRate.Normal a) (hb : OfferRate.Normal b) :
    ∃ c, product a b true = some c ∧ c.e = a.e+b.e+14 ∧
      a.m*b.m ≤ c.m*10^14 ∧ c.m*10^14 < a.m*b.m + 10^14 := by
  have hi := Nat.mul_le_mul (Nat.le_of_lt ha.2.1) (Nat.le_of_lt hb.2.1)
  have ok := (upper (d := 10^14) (a.m*b.m) (10^18) (by decide)).mpr
    (show a.m * b.m ≤ 10^18 * (10^14) by omega)
  have small : rounded (a.m*b.m) (10^14) true < 2^64 := by omega
  unfold product muldiv
  simp only [if_pos small,Option.map_some]
  exact ⟨_,rfl,rfl,ceiling _ (by decide)⟩

theorem quotient_safe (ha : OfferRate.Normal a) (hb : OfferRate.Normal b) :
    ∃ c, quotient a b false = some c ∧ c.e = a.e-b.e-17 ∧
      c.m*b.m ≤ a.m*10^17 ∧ a.m*10^17 < c.m*b.m+b.m := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 10^15) hb.1
  have hi := Nat.mul_le_mul_right (10^17) ha.2.1
  have lo := Nat.mul_le_mul_left (2^64) hb.1
  have small : rounded (a.m*10^17) b.m false < 2^64 :=
    Nat.lt_of_not_le fun high => by have := (lower _ _ pos).mp high;omega
  unfold quotient muldiv
  simp only [if_pos small,Option.map_some]
  exact ⟨_,rfl,rfl,floor _ pos⟩

theorem integral_short (h : a.e = -1 ∨ a.e = -2) :
    integral a = ⟨a.m / 10^(-a.e).toNat + 1,0⟩ := by
  rcases h with eq|eq <;> simp [integral,digits,eq] <;> omega

theorem integral_long (h : a.e ≤ -3) :
    let tenths := a.m / 10^(-a.e-1).toNat
    integral a = ⟨tenths/10 + if tenths % 10 = 0 then 0 else 1,0⟩ := by
  have neg : a.e < 0 := by omega
  have large : 2 ≤ (-a.e-1).toNat := by omega
  simp only [integral,if_pos neg,if_pos large,digits,Raw.mk.injEq,and_true]
  split <;> omega

theorem iou_digits (fit : a.m < 2^64) (large : high < a.m) :
    ∃ k ≤ 3, (digits a k).m ≤ 10*high ∧
      (∀ j < k, 10*high < (digits a j).m) ∧
      iou a = ⟨((digits a k).m+9)/10,(digits a k).e+1⟩ := by
  rw [iou,if_neg (Nat.not_le.mpr large)]
  split
  · exact ⟨0,by decide,by simp [digits];assumption,by simp,rfl⟩
  split
  · refine ⟨1,by decide,by simp [digits];assumption,?_,rfl⟩
    intro j hj
    have z : j = 0 := by omega
    simp [digits,z];omega
  split
  · refine ⟨2,by decide,by simp [digits];assumption,?_,rfl⟩
    intro j hj
    have z : j = 0 ∨ j = 1 := by omega
    rcases z with rfl|rfl <;> simp [digits] <;> omega
  · refine ⟨3,by decide,by simp [digits,high];omega,?_,rfl⟩
    intro j hj
    have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases z with rfl|rfl|rfl <;> simp [digits] <;> omega

end XRPL.CrossingRound
