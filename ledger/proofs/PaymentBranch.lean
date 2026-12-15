import RippleCalculate

/-! Path payments after preparation of the destination account.
    A present output records application of the outer sandbox to the
    raw view. This precedes the DeliverMin and retry checks. -/
namespace XRPL.PaymentBranch
open OfferCreate (Amount)
open RippleCalculate (Call)
open FlowInterface (Packet Output)

structure Facts where
  deposit : Int
  isOpen : Bool
  base : Nat
  rate : Nat
  flow : Packet → Option Output

structure Result where
  code : Int
  threw : Bool
  delivered : Option Amount
  output : Option Output
  deriving DecidableEq, Repr

def equal (x y : Amount) : Bool :=
  RippleCalculate.same x.asset y.asset &&
    x.negative == y.negative && x.exponent == y.exponent && x.mantissa == y.mantissa

def less (x y : Amount) : Option Bool :=
  if !RippleCalculate.same x.asset y.asset then none
  else if x.negative != y.negative then some x.negative
  else if x.mantissa = 0 then some (!y.negative && y.mantissa != 0)
  else if y.mantissa = 0 then some false
  else if x.exponent > y.exponent then some x.negative
  else if x.exponent < y.exponent then some (!x.negative)
  else if x.mantissa > y.mantissa then some x.negative
  else if x.mantissa < y.mantissa then some (!x.negative)
  else some false

def retry (code : Int) := decide (-99 ≤ code ∧ code < 0)
def remap (code : Int) := if retry code then (128 : Int) else code

def below (m : Option Amount) (actual : Amount) : Option Bool :=
  match m with
  | none => some false
  | some x => less actual x

def finish (want : Amount) (m : Option Amount) (y : Output) : Result :=
  if y.code = 0 ∧ equal y.actualOut want = false then
    match below m y.actualOut with
    | none => ⟨0,true,none,some y⟩
    | some true => ⟨101,false,none,some y⟩
    | some false => ⟨0,false,some y.actualOut,some y⟩
  else ⟨remap y.code,false,none,some y⟩

def invoke (f : Facts) (x : Call) := RippleCalculate.run f.base x f.rate f.flow

def run (f : Facts) (x : Call) (m : Option Amount) : Result :=
  if f.deposit ≠ 0 then ⟨f.deposit,false,none,none⟩
  else finish x.deliver m (invoke f x)

def Accepted (r : Result) := r.threw = false ∧ r.code = 0

theorem retries (k : Int) : retry (remap k) = false := by
  simp only [remap,retry,decide_eq_true_eq,decide_eq_false_iff_not]
  split <;> omega

theorem no_new_success (k : Int) : remap k = 0 ↔ k = 0 := by
  simp only [remap,retry,decide_eq_true_eq]
  split <;> omega

theorem applied (want : Amount) (m : Option Amount) (y : Output) :
    (finish want m y).output = some y := by
  unfold finish
  split
  · split <;> rfl
  rfl

end XRPL.PaymentBranch
