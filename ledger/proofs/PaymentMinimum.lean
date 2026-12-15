import PaymentDecision
import IouAmountOrder

namespace XRPL.PaymentMinimum
open OfferCreate (Amount)
open FlowInterface (Output)
open PaymentBranch
open RippleCalculate (same)
variable {x y want : Amount} {m : Option Amount} {z : Output}

def decimal (a : Amount) : StepNear.Amount :=
  ⟨if a.negative then -(a.mantissa : Int) else a.mantissa,a.exponent⟩

def signedZero (a : Amount) := a.mantissa = 0 → a.negative = false
def Whole (a : Amount) := a.exponent = 0 ∧ a.negative = false

theorem incomparable : less x y = none ↔ same x.asset y.asset = false := by
  cases s : same x.asset y.asset <;> simp [less,s] <;> (repeat' split) <;> simp

theorem equal_iff : equal x y = true ↔
    same x.asset y.asset = true ∧ x.negative = y.negative ∧ x.exponent = y.exponent ∧
      x.mantissa = y.mantissa := by simp [equal,and_assoc]

theorem defined (s : same x.asset y.asset = true) (a : signedZero x) (b : signedZero y) :
    less x y = some (IouAmount.lt (decimal x) (decimal y)) := by
  have ux : ((decimal x).mantissa < 0) ↔ x.negative = true := by
    cases h : x.negative <;> simp [decimal,h]
    exact Nat.pos_of_ne_zero (fun e => Bool.false_ne_true ((a e).symm.trans h))
  have uy : ((decimal y).mantissa < 0) ↔ y.negative = true := by
    cases h : y.negative <;> simp [decimal,h]
    exact Nat.pos_of_ne_zero (fun e => Bool.false_ne_true ((b e).symm.trans h))
  have nx : (decimal x).mantissa = 0 ↔ x.mantissa = 0 := by cases h : x.negative <;> simp [decimal,h] <;> omega
  have ny : (decimal y).mantissa = 0 ↔ y.mantissa = 0 := by cases h : y.negative <;> simp [decimal,h] <;> omega
  cases i : x.negative <;> cases j : y.negative <;>
    simp [less,s,IouAmount.lt,ux,uy,nx,ny,i,j,decimal] <;>
    (repeat' split) <;> simp_all [signedZero] <;> first | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)

theorem decimal_lt (s : same x.asset y.asset = true) (a : signedZero x) (b : signedZero y)
    (h : StepNear.Normal (decimal x)) (k : StepNear.Normal (decimal y)) :
    less x y = some true ↔
      IouAmountOrder.units (decimal x) < IouAmountOrder.units (decimal y) := by
  rw [defined s a b,Option.some.injEq,IouAmountOrder.lt_iff h k]

theorem integral (s : same x.asset y.asset = true) (a : Whole x) (b : Whole y) :
    less x y = some (decide (x.mantissa < y.mantissa)) := by
  simp [less,s,a.1,a.2,b.1,b.2]
  (repeat' split) <;> simp_all <;> first | omega | (apply Bool.eq_iff_iff.mpr; simp; omega)

theorem integral_eq (s : same x.asset y.asset = true) (a : Whole x) (b : Whole y) :
    equal x y = true ↔ x.mantissa = y.mantissa := by
  simp [equal,s,a.1,a.2,b.1,b.2]

theorem floor (s : same z.actualOut.asset want.asset = true)
    (u : same z.actualOut.asset y.asset = true)
    (a : Whole z.actualOut) (b : Whole want) (c : Whole y)
    (ok : y.mantissa ≤ want.mantissa) :
    Accepted (finish want (some y) z) ↔ z.code = 0 ∧ y.mantissa ≤ z.actualOut.mantissa := by
  rw [PaymentDecision.done,integral_eq s a b,below,integral u a c]
  simp only [Option.some.injEq,decide_eq_false_iff_not]
  omega

theorem unchanged (full : equal z.actualOut want = true) :
    finish want m z = ⟨remap z.code,false,none,some z⟩ := by simp [finish,full]

theorem failure (h : z.code ≠ 0) :
    finish want m z = ⟨remap z.code,false,none,some z⟩ := by simp [finish,h]

theorem metadata_only (ok : Accepted (finish want m z)) :
    (finish want m z).delivered.getD want =
      if equal z.actualOut want then want else z.actualOut := by
  have h := PaymentDecision.done.mp ok
  cases e : equal z.actualOut want
  · have b := h.2.resolve_left (by simp [e])
    simp [finish,e,h.1,b]
  simp [unchanged e]

end XRPL.PaymentMinimum
