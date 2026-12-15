import Exchange

/-! MPT transfer fee guard used on the post-crossing TakerPays.
    The denominator is always positive. This module uses the nonnegative
    domain of Exchange.mulRatio and its explicit overflow constructor. -/
namespace XRPL.OfferFee

abbrev one : Nat := 1000000000
abbrev cap : Nat := 2^63-1

def tryMulRatio (pays rate : Nat) : Option Int :=
  match Exchange.mulRatio pays rate Exchange.parity true with
  | .convert z => some z
  | _ => none

def cannotRest (mptV2 paysMPT : Bool) (pays rate : Nat) : Bool :=
  mptV2 && paysMPT && rate != one && (tryMulRatio pays rate).isNone

def blocked (mptV2 paysMPT : Bool) (quality pays rate : Nat) : Bool :=
  (mptV2 && quality == 0) || cannotRest mptV2 paysMPT pays rate

def limit (rate : Nat) := cap * one / rate

variable {x y r q : Nat} {mptV2 paysMPT : Bool}

theorem release_constants : (one : Int) = Exchange.parity ∧ (cap : Int) = Exchange.maxAmount ∧
    cap = 0x7fffffffffffffff ∧ one = 10^9 := by decide

theorem intermediate (fit : x ≤ cap) (rate : r < 2^32) :
    x*r < 2^95 ∧ 0 ≤ Exchange.charge x r ∧ Exchange.charge x r ≤ Exchange.wide := by
  have a : Exchange.minAmount ≤ (x : Int) ∧ (x : Int) ≤ Exchange.maxAmount := by
    unfold Exchange.minAmount Exchange.maxAmount
    unfold cap at fit
    omega
  have b : 0 ≤ (r : Int) ∧ (r : Int) ≤ Exchange.maxRate := by
    unfold Exchange.maxRate
    omega
  have p := (Exchange.wide_product a b).2
  rw [← Int.ofNat_mul] at p
  exact ⟨Int.ofNat_lt.mp p,Exchange.ratio_nonnegative _ (Int.ofNat_nonneg _) b.1
      (by decide : 0 < Exchange.parity),
    (Exchange.wide_rounding true a b (by decide : 0 < Exchange.parity)).2⟩

theorem charge_le (x r z : Nat) :
    Exchange.charge x r ≤ (z : Int) ↔ x*r ≤ z*one := by
  rw [Exchange.charge,Exchange.ceil_least _ _ (Int.ofNat_nonneg _) (by decide : 0 < Exchange.parity),
    ← release_constants.1, ← Int.ofNat_mul, ← Int.ofNat_mul, Int.ofNat_le]

theorem charge_nat (x r : Nat) :
    Exchange.charge x r = ((x*r + (one-1)) / one : Nat) := by
  have nz := Exchange.ratio_nonnegative true (Int.ofNat_nonneg x) (Int.ofNat_nonneg r)
    (by decide : 0 < Exchange.parity)
  change 0 ≤ Exchange.charge x r at nz
  have least (z : Nat) :
      Exchange.charge x r ≤ (z : Int) ↔ (x*r + (one-1)) / one ≤ z := by
    rw [charge_le,Nat.div_le_iff_le_mul (by decide : 0 < one)]
    unfold one
    omega
  have lower := (least _).mpr (Nat.le_refl _)
  have upper := (least (Exchange.charge x r).toNat).mp (by omega)
  omega

theorem ratio_cases (x r : Nat) :
    tryMulRatio x r = if x*r ≤ cap*one then some (Exchange.charge x r) else none := by
  have ok := charge_le x r cap
  rw [release_constants.2.1, Exchange.charge, Exchange.up] at ok
  simp only [tryMulRatio,Exchange.mulRatio,show Exchange.parity ≠ 0 by decide,if_false,GT.gt]
  by_cases good : x*r ≤ cap*one
  · rw [if_neg (Int.not_lt.mpr (ok.mpr good)),if_pos good]
    rfl
  · rw [if_pos (Int.lt_of_not_ge (mt ok.mp good)),if_neg good]

theorem overflow : tryMulRatio x r = none ↔ cap*one < x*r := by
  rw [ratio_cases]
  split <;> simp_all

theorem converted {z : Int} : tryMulRatio x r = some z ↔
    x*r ≤ cap*one ∧ z = ((x*r + (one-1)) / one : Nat) := by
  rw [ratio_cases,charge_nat]
  split <;> rename_i cond <;> simp only [cond,Option.some.injEq,true_and,false_and,reduceCtorEq,eq_comm]

theorem at_parity (fit : x ≤ cap) : tryMulRatio x one = some (x : Int) := by
  rw [ratio_cases,if_pos (Nat.mul_le_mul_right one fit),Exchange.charge,release_constants.1]
  exact congrArg some (Exchange.parity_identity _ _)

theorem threshold (positive : 0 < r) :
    tryMulRatio x r = none ↔ limit r < x := by
  rw [overflow,← Nat.not_le,limit,← Nat.not_le,Nat.le_div_iff_mul_le positive]

theorem boundary (positive : 0 < r) :
    tryMulRatio (limit r) r = some (Exchange.charge (limit r) r) ∧
    tryMulRatio (limit r + 1) r = none := by
  rw [ratio_cases,if_pos (show limit r * r ≤ cap*one from Nat.div_mul_le_self _ _),threshold positive]
  exact ⟨rfl,Nat.lt_succ_self _⟩

theorem cannot_iff (fit : x ≤ cap) : cannotRest mptV2 paysMPT x r = true ↔
    mptV2 = true ∧ paysMPT = true ∧ cap*one < x*r := by
  by_cases par : r = one
  · subst r
    have hi := Nat.mul_le_mul_right one fit
    simp [cannotRest,Nat.not_lt_of_le hi]
  · simp only [cannotRest,Bool.and_eq_true,bne_iff_ne,show r ≠ one from par,not_false_eq_true,and_true,
      Option.isNone_iff_eq_none,overflow,and_assoc]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,par,h.2.2⟩⟩

theorem blocked_iff (fit : x ≤ cap) : blocked mptV2 paysMPT q x r = true ↔
    mptV2 = true ∧ (q = 0 ∨ paysMPT = true ∧ cap*one < x*r) := by
  rw [blocked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,cannot_iff fit,and_or_left]

theorem passes_iff (fit : x ≤ cap) : blocked true paysMPT q x r = false ↔
    q ≠ 0 ∧ (paysMPT = true → x*r ≤ cap*one) := by
  rw [Bool.eq_false_iff,Ne,blocked_iff fit]
  simp

theorem post_cross (positive : 0 < r) (fit : x ≤ cap) (lt : y ≤ x)
    (ok : blocked true true q x r = false) : blocked true true q y r = false := by
  obtain ⟨nonzero,good⟩ := (passes_iff fit).mp ok
  have low := (Nat.le_div_iff_mul_le positive).mpr (good rfl)
  exact (passes_iff (Nat.le_trans lt fit)).mpr
    ⟨nonzero,fun _ => (Nat.le_div_iff_mul_le positive).mp (Nat.le_trans lt low)⟩

theorem remainder_recovers (positive : 0 < r) (fit : x ≤ cap) (less : y ≤ x)
    (qOK : q ≠ 0) : blocked true true q x r = true ∧ blocked true true q y r = false ↔
      y ≤ limit r ∧ limit r < x := by
  have smaller := Nat.le_trans less fit
  rw [blocked_iff fit,passes_iff smaller]
  have h : limit r < x ↔ cap*one < x*r := by
    rw [← threshold positive,overflow]
  rw [h]
  simp [limit,Nat.le_div_iff_mul_le positive,qOK,and_comm]

theorem example_threshold : limit 1250000000 = 7378697629483820645 ∧
    tryMulRatio 7378697629483820645 1250000000 = some 9223372036854775807 ∧
    tryMulRatio 7378697629483820646 1250000000 = none ∧
    blocked true true 1 7378697629483820645 1250000000 = false ∧
    blocked true true 1 7378697629483820646 1250000000 = true ∧
    blocked false true 0 7378697629483820646 1250000000 = false := by decide

end XRPL.OfferFee
