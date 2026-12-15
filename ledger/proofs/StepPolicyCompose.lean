import StepPolicyQuality
import CrossingMath

/-! Refinement of the fee composer to the crossing arithmetic projection.
    This includes the native rate quotient and the scaled product used
    before the decimal constructor. -/
namespace XRPL.StepPolicyCompose
open StepPolicyFees (Range)
open StepPolicyQuality (Compose)
open Crossing (Calc)
open CrossingMath (Ops native operate asAmount noIssue normalize raw)
open CrossingRound (product canonical)
open OfferRate (Raw Normal decode encode)
open Activation (Rules)

def scaled (n : Nat) : Raw := ⟨n*10^6,-6⟩

def numerator (input : Nat) := (scaled input).m * 10^17
def floor (input output : Nat) := numerator input / (scaled output).m
def nudge (input output : Nat) : Raw := ⟨floor input output + 5,-17⟩

def constructor (o : Ops) (input output : Nat) : Option Raw :=
  match o.make false noIssue (nudge input output) with
  | .ok a => some (raw a)
  | _ => none

def cost (o : Ops) (input output : Nat) :=
  OfferRate.getRate (native output) (constructor o input output)

def packed : Calc OfferCreate.Amount → Calc Nat
  | .ok result => .ok (encode (raw result))
  | .overflow => .overflow
  | .exception => .exception

def compose (r : Rules) (o : Ops) : Compose := fun output input q =>
  packed (operate r o .gross (asAmount (decode (cost o input output))) (decode q) noIssue)

variable {x y q : Nat} {r : Rules} {o : Ops} {a b : Raw}

theorem normalized (h : Range x) : normalize 15 ⟨x,0⟩ = scaled x := by
  unfold Range StepPolicy.one at h
  rw [normalize,if_pos (by change x < 10^15; omega)]
  rw [normalize,if_pos (by change x * 10 < 10^15; omega)]
  rw [normalize,if_pos (by change x * 10 * 10 < 10^15; omega)]
  rw [normalize,if_pos (by change x * 10 * 10 * 10 < 10^15; omega)]
  rw [normalize,if_pos (by change x * 10 * 10 * 10 * 10 < 10^15; omega)]
  rw [normalize,if_pos (by change x * 10 * 10 * 10 * 10 * 10 < 10^15; omega)]
  rw [normalize,if_neg (by change ¬ x * 10 * 10 * 10 * 10 * 10 * 10 < 10^15; omega)]
  simp only [scaled,Nat.mul_assoc]
  rfl

theorem scaled_normal (h : Range x) : Normal (scaled x) := by
  unfold Range StepPolicy.one at h
  simp only [Normal,scaled]
  omega

theorem floor_bound (hx : Range x) (hy : Range y) :
    5 * 10^16 ≤ floor x y ∧ floor x y ≤ 2 * 10^17 := by
  unfold Range StepPolicy.one at hx hy
  have pos : 0 < (scaled y).m := by simp [scaled];omega
  rw [floor,Nat.le_div_iff_mul_le pos,Nat.div_le_iff_le_mul pos]
  simp only [scaled,numerator]
  omega

theorem exact_floor (a b d : Nat) (h : a * d / b < 2^64) :
    CrossingRound.muldiv a d b false = some (a * d / b) := by
  unfold CrossingRound.muldiv
  have eq : CrossingRound.rounded (a*d) b false = a*d/b := by
    rw [CrossingRound.rounded,if_neg (by decide),Nat.add_zero]
  rw [eq,if_pos h]

theorem division (a b : Nat) (h : a * 10^17 / b < 2^64) :
    CrossingRound.quotient ⟨a,-6⟩ ⟨b,-6⟩ false = some ⟨a * 10^17 / b,-17⟩ := by
  rw [CrossingRound.quotient,exact_floor a b _ h]
  rfl

theorem quotient (hx : Range x) (hy : Range y) :
    CrossingRound.quotient (normalize 15 ⟨x,0⟩) (normalize 15 ⟨y,0⟩) false =
      some ⟨floor x y,-17⟩ ∧
    (nudge x y).m < 2^63 ∧ (nudge x y).e = -17 := by
  obtain ⟨lo,hi⟩ := floor_bound hx hy
  refine ⟨?_,by simp only [nudge];omega,rfl⟩
  rw [normalized hx,normalized hy]
  have le : floor x y < 2^64 := by omega
  exact division (x*10^6) (y*10^6) le

theorem linked (r : Rules) (o : Ops) (input q : Nat)
    (same : o.env.quotient (native input) (native StepPolicy.one) =
      constructor o input StepPolicy.one) :
    compose r o StepPolicy.one input q = CrossingMath.compose r o input q := by
  have eq : OfferRate.rate o.env (native Crossing.one) (native input) =
      cost o input StepPolicy.one := by
    change OfferRate.getRate (native StepPolicy.one)
      (o.env.quotient (native input) (native StepPolicy.one)) = _
    rw [same]
    rfl
  unfold CrossingMath.compose compose
  simp only [eq]
  cases operate r o .gross (asAmount (decode (cost o input StepPolicy.one))) (decode q) noIssue <;>
    rfl

theorem fee_word (hy : Range y) (ha : Normal a) (made : constructor o x y = some a) :
    cost o x y = encode a ∧ decode (cost o x y) = a := by
  have ny : y ≠ 0 := Nat.ne_of_gt (StepPolicyFees.width hy).1
  have nz : a.m ≠ 0 := by have := ha.1;omega
  have word : cost o x y = encode a := by simp [cost,OfferRate.getRate,made,native,ny,nz]
  exact ⟨word,word ▸ OfferRate.inverse ha⟩

theorem composed (r : Rules) (hy : Range y) (ha : Normal a) (hb : Normal b)
    (made : constructor o x y = some a) :
    ∃ z, product a b true = some z ∧ z.e = a.e+b.e+14 ∧
      a.m*b.m ≤ z.m*10^14 ∧ z.m*10^14 < a.m*b.m+10^14 ∧
      compose r o y x (encode b) =
        packed (CrossingMath.snap .gross noIssue
          (o.make false noIssue (canonical noIssue z))) := by
  obtain ⟨z,computed,ex,lo,hi⟩ := CrossingRound.product_safe ha hb
  refine ⟨z,computed,ex,lo,hi,?_⟩
  rw [compose,(fee_word hy ha made).2,OfferRate.inverse hb]
  have nz : (asAmount a).mantissa ≠ 0 := by change a.m ≠ 0; have := ha.1; omega
  have positive : b.m ≠ 0 := by have := hb.1; omega
  have attr : CrossingMath.directed r .gross (asAmount a).asset noIssue = false := rfl
  rw [CrossingMath.ordinary attr nz positive]
  have obs : CrossingMath.legacy .gross (asAmount a) b noIssue =
      some (canonical noIssue z) := by
    change (product a b true).map (canonical noIssue) = _
    rw [computed]
    rfl
  simp only [obs]
  rfl

end XRPL.StepPolicyCompose
