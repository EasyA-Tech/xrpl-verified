import LegacyMptNumber
import IouAmountExample

/-! Decimal AMM swap operations on nonnegative typed amounts. An integral
amount has exponent 0. The IOU operands use the signed canonical projection.
The active rounding mode for each stage is explicit. -/
namespace XRPL.PoolSwap
open IouAmount (Scale Mode Config signed)
abbrev Amount := StepNear.Amount

inductive Kind where
  | xrp | mpt | iou
  deriving DecidableEq, Repr

def integral (n : Nat) : Amount := ⟨n,0⟩

def zero (k : Kind) : Amount := if k = .iou then IouAmount.zero else integral 0

def maximum : Kind → Amount
  | .xrp => integral (10^17)
  | .mpt => integral (2^63-1)
  | .iou => ⟨10^16-1,80⟩

def valid (k : Kind) (a : Amount) : Prop :=
  0 ≤ a.mantissa ∧ if k = .iou then IouAmount.Normal a
    else a.exponent = 0 ∧ a.mantissa ≤ (maximum k).mantissa

def wrap (v : Nat × Int) (b : Bool := false) : Amount := ⟨signed b v.1,v.2⟩

def magnitude (a : Amount) : Nat × Int := (a.mantissa.natAbs,a.exponent)

def cast (c : Config) (x : Amount) : Amount :=
  let b := decide (x.mantissa < 0)
  wrap (IouAmount.number c b x.mantissa.natAbs x.exponent false) b

def negate (a : Amount) : Amount := ⟨-a.mantissa,a.exponent⟩

def plus (c : Config) (a b : Amount) : Amount :=
  if b.mantissa = 0 then a
  else if a.mantissa = 0 then b
  else if a = negate b then ⟨0,-2147483648⟩
  else
    let v := if a.exponent < b.exponent then IouAmount.addNumbers c b a
      else IouAmount.addNumbers c a b
    wrap v (IouAmount.lt a (negate b))

def minus (c : Config) (a b : Amount) := plus c a (negate b)

/-- Both factors in AMM swaps are nonnegative. -/
def times (c : Config) (a b : Amount) : Amount :=
  wrap (LegacyMptNumber.times c (magnitude a) (magnitude b))

/-- Calls with a zero or negative denominator are handled before division. -/
def divided (c : Config) (a b : Amount) : Amount :=
  wrap (LegacyMptNumber.divided c (magnitude a) (magnitude b))

def fee (s : Scale) (t : Nat) :=
  let u : Config := ⟨s,.up⟩
  divided u (cast u (integral t)) (cast u (integral 100000))

def factor (s : Scale) (t : Nat) :=
  let d : Config := ⟨s,.down⟩
  minus d (cast d (integral 1)) (fee s t)

/-- The requested mode changes integral conversion only. IOU conversion
uses the active rounding mode. -/
def typed (c : Config) (k : Kind) (a : Amount) (m : Mode) : Option Amount :=
  if k = .iou then (IouAmount.make c a.mantissa a.exponent).toOption
  else if a.mantissa = 0 then some (integral 0)
  else (LegacyMptNumber.integral m (magnitude a)).map integral

def scaleBy (c : Config) (k : Kind) (a : Amount) (n : Nat) (e : Int) (m : Mode) :
    Option Amount :=
  typed c k (times c (cast c a) (cast c ⟨n,e⟩)) m

def scaleFib (c : Config) (k : Kind) (a : Amount) (n : Nat) : Option Amount :=
  if k = .xrp then
    let v := a.mantissa.toNat * n
    if v > IouAmount.cap then none else typed c k (cast c (integral v)) .down
  else scaleBy c k a n 0 .down

def difference (s : Scale) (k : Kind) (b y : Amount) : Option Amount :=
  if k = .iou then (IouAmount.sub ⟨s,.down⟩ b y).toOption
  else some ⟨b.mantissa-y.mantissa,0⟩

def numerator (s : Scale) (a b : Amount) : Amount :=
  let u : Config := ⟨s,.up⟩
  times u (cast u a) (cast u b)

def denominator (s : Scale) (a x : Amount) (t : Nat) : Amount :=
  let d : Config := ⟨s,.down⟩
  plus d (cast d a) (times d (cast d x) (factor s t))

def swapIn (s : Scale) (_ki ko : Kind) (a b x : Amount) (t : Nat) : Option Amount :=
  let d : Config := ⟨s,.down⟩
  let denom := denominator s a x t
  if denom.mantissa ≤ 0 then some (zero ko)
  else
    let ratio := divided ⟨s,.up⟩ (numerator s a b) denom
    let out := minus d (cast d b) ratio
    if out.mantissa < 0 then some (zero ko)
    else typed d ko out .down

def swapOut (s : Scale) (ki ko : Kind) (a b y : Amount) (t : Nat) : Option Amount := do
  let u : Config := ⟨s,.up⟩
  let denom ← difference s ko b y
  if denom.mantissa ≤ 0 then some (maximum ki)
  else
    let ratio := divided u (numerator s a b) (cast u denom)
    let extra := minus u ratio (cast u a)
    if extra.mantissa < 0 then some (zero ki)
    else typed u ki (divided u extra (factor s t)) .up

def inUnits (s : Scale) (ki ko : Kind) (a b x t : Nat) : Option Nat :=
  (swapIn s ki ko (integral a) (integral b) (integral x) t).map (fun z => z.mantissa.toNat)

def outUnits (s : Scale) (ki ko : Kind) (a b y t : Nat) : Option Nat :=
  (swapOut s ki ko (integral a) (integral b) (integral y) t).map (fun z => z.mantissa.toNat)

end XRPL.PoolSwap
