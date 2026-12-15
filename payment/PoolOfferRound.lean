import PoolOfferCeil
import OfferRate

/-! Rounded quality arithmetic for nonnegative caps and nonnegative decoded
    rates. The quality operand is an IOU. Multiplication is always strict
    at the AMM offer's output limit. -/
namespace XRPL.PoolOfferRound
open PoolOffer (Offer)
open PoolOfferCeil (Arithmetic Calculation)
open PoolSwap (Amount Kind cast integral zero maximum typed)
open IouAmount (Scale Config Mode make cap)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)

def mode (up : Bool) : Mode := if up then .up else .down

def rate (c : Config) (q : Nat) : Option Amount :=
  let a := OfferRate.decode q
  (make c a.m a.e).toOption

def smallest (k : Kind) : Amount := if k = .iou then IouAmount.minPositive else integral 1

def snap (k : Kind) (up : Bool) (a : Amount) : Amount :=
  if up && a.mantissa == 0 then smallest k else a

def finish (k : Kind) (up : Bool) (a : Option Amount) : Calculation :=
  match a with
  | none => .overflow
  | some z =>
    if k = .xrp && z.mantissa > (maximum k).mantissa then .failure
    else .value (snap k up z)

def number (c : Config) (k : Kind) (x y : Amount) (up divide : Bool) :=
  let d : Config := {c with mode := mode up}
  let z := if divide then PoolSwap.divided d (cast d x) (cast d y)
    else PoolSwap.times d (cast d x) (cast d y)
  finish k up (typed d k z d.mode)

/-- Truncate until the next ceiling division fits the 16-digit range. -/
def shrink : Nat → Nat → Int → Nat × Int
  | 0,n,e => (n,e)
  | fuel+1,n,e =>
    if n > 10*(10^16-1) then shrink fuel (n/10) (e+1) else (n,e)

def canonical (k : Kind) (strict : Bool) (n : Nat) (e : Int) : Nat × Int :=
  if k = .iou then
    if n ≤ 10^16-1 then (n,e) else
    let p := shrink 4 n e
    ((p.1+9)/10,p.2+1)
  else if e ≥ 0 then (n,e) else
    let digits := (-1-e).toNat
    let d := 10^digits
    let bump := if strict then (if n%d ≠ 0 then 10 else 9)
      else if digits ≥ 2 then 9 else 10
    ((n/d+bump)/10,0)

def materialize (c : Config) (k : Kind) (up : Bool) (p : Nat × Int) : Calculation :=
  if k = .iou then
    if p.1 > cap then .overflow else finish k up (make c p.1 p.2).toOption
  else if p.1 = 0 || p.2 ≤ -20 then .value (snap k up (zero k))
  else if (k = .xrp && p.2 > 17) || p.2 > 18 then .failure
  else finish k up ((LegacyMptNumber.integral c.mode p).map integral)

def scaled (c : Config) (k : Kind) (x y : Amount) (up divide strict : Bool) : Calculation :=
  let shift := 15 - IouAmount.floorLog x.mantissa.toNat
  let lhs := x.mantissa.toNat * 10^shift
  let rhs := y.mantissa.toNat
  let exponent := x.exponent - shift
  let numerator := if divide then lhs * 10^17 else lhs * rhs
  let denominator := if divide then rhs else 10^14
  let n := (numerator + (if up then denominator-1 else 0)) / denominator
  let e := if divide then exponent-y.exponent-17 else exponent+y.exponent+14
  let rounding := if divide then (if strict then mode up else c.mode) else .towardZero
  if n ≥ 2^64 then .overflow else
  materialize {c with mode := rounding} k up
    (if up then canonical k (!divide) n e else (n,e))

def directed (r : Option Rules) (ki ko : Kind) (divide : Bool) :=
  (ki == .mpt || ko == .mpt) &&
    r.all (fun u => enabled u featureMPTokensV2.id || (divide && enabled u fixCleanup3_5_0.id))

def calculate (c : Config) (r : Option Rules) (ki ko : Kind) (x y : Amount)
    (up divide strict : Bool) : Calculation :=
  if divide && y.mantissa == 0 then .failure else
  if x.mantissa = 0 || y.mantissa = 0 then .value (zero ko) else
  if directed r ki ko divide then number c ko x y up divide
  else scaled c ko x y up divide strict

def divide (c : Config) (r : Option Rules) (ki ko : Kind) (fixed : Bool) (q : Nat)
    (x : Amount) (up : Bool) : Option Amount := do
  let y ← rate c q
  match calculate c r ki ko x y (if fixed then up else true) true fixed with
  | .value v => return v
  | _ => none

def multiply (c : Config) (r : Option Rules) (ki ko : Kind) (q : Nat)
    (x : Amount) (up : Bool) : Calculation :=
  match rate c q with
  | none => .overflow
  | some y => calculate c r ko ki x y up false true

def arithmetic (c : Config) (r : Option Rules) (o : Offer) : Arithmetic :=
  ⟨divide c r o.ki o.ko,multiply c r o.ki o.ko⟩

theorem decoded (c : Config) {a : OfferRate.Raw} (h : OfferRate.Normal a) :
    rate c (OfferRate.encode a) = some ⟨a.m,a.e⟩ := by
  rw [rate,OfferRate.inverse h]
  have ok : IouAmount.Normal ⟨a.m,a.e⟩ := .inr h
  exact congrArg Except.toOption (IouAmountLaw.make_id ok c)

end XRPL.PoolOfferRound
