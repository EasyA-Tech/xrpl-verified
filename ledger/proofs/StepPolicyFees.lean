import StepPolicy

/-! Transfer rates from the account and MPToken issuance projections.
    Apply the previous-step exceptions before the AMM output waiver. -/
namespace XRPL.StepPolicyFees
open StepPolicy (Policy Book one transfers rate inRate outRate rates)
open OfferCreate (Asset)

structure View where
  account : Nat → Option Nat
  fee : Nat → Nat → Option Nat

def base (v : View) : Asset → Nat
  | .issue _ i => (v.account i).getD one
  | .mpt n i => one + 10000 * (v.fee n i).getD 0

def Bounded (v : View) :=
  (∀ i r, v.account i = some r → one ≤ r ∧ r ≤ 2 * one) ∧
  (∀ n i f, v.fee n i = some f → f ≤ 50000)

def quoted (v : View) (p : Policy) (b : Book) (redeems ownerPays : Bool) :=
  transfers p b redeems ownerPays (base v b.input) (base v b.output)

def final (v : View) (p : Policy) (b : Book) (redeems ownerPays : Bool)
    (owner : Nat) (isAMM : Bool) :=
  let pair := quoted v p b redeems ownerPays
  rates p owner pair.1 pair.2 isAMM

def Range (r : Nat) := one ≤ r ∧ r ≤ 2 * one

variable {v : View} {p : Policy} {b : Book} {a : Asset} {r : Nat}

theorem one_range : Range one := by unfold Range one; decide

theorem base_range (ok : Bounded v) (a : Asset) : Range (base v a) := by
  cases a with
  | issue c i =>
    cases h : v.account i with
    | none => simpa [base,h] using one_range
    | some n => simpa [base,h,Range] using ok.1 i _ h
  | mpt n i =>
    cases h : v.fee n i with
    | none => simpa [base,h] using one_range
    | some f =>
      have limit := ok.2 n i f h
      simp only [base,h,Option.getD_some,Range,one]
      omega

theorem transfer_range (ok : Bounded v) (a deliver : Asset) (dst : Nat) :
    Range (rate a deliver dst (base v a)) := by
  have h := base_range ok a
  cases a <;> simp only [rate] <;> split <;> first | exact one_range | exact h

theorem quoted_range (ok : Bounded v) (p : Policy) (b : Book) (redeems ownerPays : Bool) :
    Range (quoted v p b redeems ownerPays).1 ∧ Range (quoted v p b redeems ownerPays).2 := by
  simp only [quoted,transfers]
  constructor <;> split <;> first | exact transfer_range ok _ _ _ | exact one_range

theorem final_range (ok : Bounded v) (p : Policy) (b : Book) (redeems ownerPays : Bool)
    (owner : Nat) (amm : Bool) :
    Range (final v p b redeems ownerPays owner amm).1 ∧
    Range (final v p b redeems ownerPays owner amm).2 := by
  obtain ⟨a,d⟩ := quoted_range ok p b redeems ownerPays
  simp only [final,rates,inRate,outRate]
  constructor
  · split <;> first | exact one_range | exact a
  · split
    · exact one_range
    · split <;> first | exact one_range | exact d

theorem width (ok : Range r) : 0 < r ∧ r < 2^32 := by
  unfold Range one at ok
  omega

theorem token_parity (n i dst : Nat) (g : Asset) :
    rate (.mpt n i) g dst r = one ↔
      r = one ∨ (g = .mpt n i ∧ i = dst) := by
  simp only [rate,Asset.same,Asset.native,Bool.false_and,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  split
  · next h => exact iff_of_true rfl (.inr ⟨h.1.symm,h.2⟩)
  · next h =>
    have no : ¬ (g = .mpt n i ∧ i = dst) := fun x => h ⟨x.1.symm,x.2⟩
    simp [no]

theorem issue_parity (c i dst : Nat) (g : Asset) :
    rate (.issue c i) g dst r = one ↔ r = one ∨ i = 0 ∨ i = dst := by
  by_cases h : i = 0 <;> by_cases x : i = dst <;> simp [rate,h,x]

theorem input_parity (p : Policy) (owner tr : Nat) :
    inRate p owner tr = one ↔ tr = one ∨
      (p.crossing = true ∧ p.prevSrc = some owner) := by
  unfold inRate
  split <;> simp_all

theorem output_parity (p : Policy) (owner a z : Nat) (amm : Bool) :
    (rates p owner a z amm).2 = one ↔ amm = true ∨ z = one ∨
      (p.crossing = true ∧ p.prevBook = true ∧ owner = p.dst) := by
  cases amm
  · simp only [rates,outRate,Bool.false_eq_true,if_false,false_or]
    split <;> simp_all [and_assoc]
  simp [rates]

theorem payment (h : p.crossing = false) (owner x y : Nat) :
    rates p owner x y false = (x,y) ∧ rates p owner x y true = (x,one) := by
  simp [rates,inRate,outRate,h]

theorem direct_owner (cross : p.crossing = true) (owner x y : Nat)
    (fromOwner : p.prevSrc = some owner) (amm : Bool) :
    (rates p owner x y amm).1 = one := by simp [rates,inRate,cross,fromOwner]

end XRPL.StepPolicyFees
