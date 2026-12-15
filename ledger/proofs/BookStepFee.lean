import BookStepLimits
import Exchange
import StepPolicyFees

/-! Exact positive transfer rates and the maximal affordable MPT output before
    a possible input-side issuance limit. -/
namespace XRPL.BookStepFee
open BookStep Exchange
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2)
open StepPolicy (one)

variable {r : Rules} {c : Context} {m : Math} {o : Offer} {v : StepPolicyFees.View}
  {amt g funds : Nat}

def integral (a n d : Nat) (up : Bool) :=
  match mulRatio a n d up with
  | .convert z => some z.toNat
  | _ => none

def Integral (m : Math) := m.ratio = integral

def TooMuch (m : Math) (amt g funds : Nat) :=
  m.ratio amt g one true = none ∨
    ∃ due, m.ratio amt g one true = some due ∧ funds < due

def Affordable (m : Math) (amt g funds out due : Nat) :=
  out < amt ∧ m.ratio funds one g false = some out ∧ m.ratio out g one true = some due ∧
    due ≤ funds ∧ (funds : Int) < charge ((out : Int) + 1) g ∧
    (∀ q : Nat, charge q g ≤ (funds : Int) ↔ q ≤ out)

theorem rates (ok : StepPolicyFees.Bounded v)
    (hi : c.trIn = StepPolicyFees.base v c.book.input)
    (ho : c.trOut = StepPolicyFees.base v c.book.output) (o : Offer) :
    StepPolicyFees.Range (charges c o).1 ∧ StepPolicyFees.Range (charges c o).2 := by
  unfold charges
  rw [hi,ho]
  exact StepPolicyFees.final_range ok _ _ _ _ _ _

theorem excessive (kernel : Integral m) (too : TooMuch m amt g funds) :
    mulRatio amt g parity true = .overflow ∨ (funds : Int) < charge amt g := by
  unfold Integral at kernel
  have same : (one : Int) = parity := rfl
  simp only [TooMuch,kernel,integral,same] at too
  cases h : mulRatio amt g parity true with
  | overflow => exact .inl rfl
  | zeroDenominator => simp [mulRatio,show parity ≠ 0 by decide] at h;split at h <;> contradiction
  | convert z =>
    have eq := (convert_in_range (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) (by decide) h).2.2
    simp [h] at too
    change z = charge amt g at eq
    right;omega

theorem optimal (kernel : Integral m) (bounded : (funds : Int) ≤ maxAmount)
    (rate : one ≤ g) (too : TooMuch m amt g funds) :
    ∃ out due, Affordable m amt g funds out due := by
  have high : parity ≤ (g : Int) := Int.ofNat_le.mpr rate
  have pos : 0 < (g : Int) := Int.lt_of_lt_of_le (by decide : 0 < parity) high
  obtain ⟨less,lo,_,nonneg,upper,next,downEq,upEq⟩ :=
    clipped_offer (Int.ofNat_nonneg _) bounded high (excessive kernel too)
  unfold Integral at kernel
  refine ⟨(deliverable funds g).toNat,(charge (deliverable funds g) g).toNat,
    ?_,?_,?_,?_,?_,?_⟩
  · apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg lo]
    exact less
  · rw [kernel,integral,show (one : Int) = parity by rfl,downEq]
  · rw [kernel,integral,show (one : Int) = parity by rfl,Int.toNat_of_nonneg lo,upEq]
  · apply Int.ofNat_le.mp
    rw [Int.toNat_of_nonneg nonneg]
    exact upper
  · rw [Int.toNat_of_nonneg lo]
    exact next
  · intro q
    rw [within_budget _ _ pos,← Int.ofNat_le,Int.toNat_of_nonneg lo]

theorem clips (token : c.book.output.token = true) (limited : o.funded = false)
    (too : TooMuch m o.amount.get (charges c o).2 o.funds)
    {cost : Nat} (first : m.ratio (cap c o o.amount.pay) (charges c o).1 one true = some cost) :
    prepare r c m o = clipped r c m o (charges c o).1 (charges c o).2 o.funds := by
  rcases too with err|⟨due,ok,lack⟩
  · simp [prepare,token,limited,first,err]
  · simp [prepare,token,limited,first,ok,lack]

theorem zero {out due i : Nat} {net : Amounts} {cost : Nat}
    (budget : Affordable m o.amount.get g o.funds out due)
    (flag : enabled r featureMPTokensV2.id = true)
    (limited : m.limitOut o.amount out false = some net)
    (costEq : m.ratio (cap c o net.pay) i one true = some cost)
    (bad : out = 0 ∨ net.pay = 0) :
    clipped r c m o i g o.funds = some (.remove o.unchanged) := by
  simp [clipped,flag,budget.2.1,limited,costEq,bad]

theorem positive {out due i : Nat} {net : Amounts} {cost : Nat}
    (token : c.book.output.token = true)
    (budget : Affordable m o.amount.get g o.funds out due)
    (limited : m.limitOut o.amount out false = some net)
    (costEq : m.ratio (cap c o net.pay) i one true = some cost)
    (nonempty : out ≠ 0 ∧ net.pay ≠ 0) :
    clipped r c m o i g o.funds =
      limitInput c m o ⟨o.key,net,⟨cost,out⟩,due,i,g,false⟩ := by
  simp [clipped,token,budget.2.1,budget.2.2.1,limited,costEq,nonempty.1,nonempty.2]

end XRPL.BookStepFee
