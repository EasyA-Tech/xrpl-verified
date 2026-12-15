import OfferDecision

/-! OfferCreate::flowCross. Input packets have already undergone any tick
    adjustment. The taker's input is the offer's gets, its output the pays. -/
namespace XRPL.Crossing
open OfferCreate (Amount Packet Asset flag)
open OfferDecision (Cross)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)

inductive Calc (α : Type) where
  | ok (value : α)
  | overflow
  | exception
  deriving Repr, DecidableEq

/-- Arithmetic observations. quality takes (out,in), returning a packed word.
    Each rounding direction is fixed by its call site. None means an exception. -/
structure Math where
  quality : Amount → Amount → Nat
  gross : Amount → Nat → Calc Amount
  ratio : Nat → Nat → Option Amount
  compose : Nat → Nat → Calc Nat
  net : Amount → Nat → Option Amount
  minus : Amount → Amount → Option Amount
  sell : Amount → Nat → Asset → Option Amount
  buy : Amount → Nat → Asset → Option Amount

inductive Removal
  | absent
  | code (value : Int)
  | peekFailure
  | exception
  deriving Repr, DecidableEq

structure Stale where
  index : Nat
  primary : Removal
  cancel : Removal
  deriving Repr, DecidableEq

structure Reply where
  code : Int
  actualIn : Amount
  actualOut : Amount
  removable : List Stale
  deriving Repr, DecidableEq

structure Facts where
  start : Option Amount
  transfer : Option Nat
  response : Option Reply
  finish : Option Amount
  deriving Repr, DecidableEq

structure Attempt where
  index : Nat
  primary : Bool
  status : Option Int
  deriving Repr, DecidableEq

structure Request where
  deliver : Amount
  source : Nat
  destination : Nat
  viaXRP : Bool
  defaultPath : Bool
  partialPayment : Bool
  ownerPays : Bool
  sell : Bool
  threshold : Nat
  sendMax : Amount
  domain : Option Nat
  deriving Repr, DecidableEq

structure Result where
  cross : Cross
  request : Option Request
  attempts : List Attempt
  targets : List Nat
  deriving Repr, DecidableEq

def drops (z : Result) (primary : Bool) : List Nat :=
  z.attempts.filterMap fun a =>
    if a.primary = primary ∧ a.status = some 0 then some a.index else none

structure Call where
  index : Nat
  primary : Bool
  result : Removal
  deriving Repr, DecidableEq

def calls (xs : List Stale) : List Call :=
  xs.flatMap fun e => [⟨e.index,true,e.primary⟩,⟨e.index,false,e.cancel⟩]

structure Sweep where
  attempts : List Attempt
  stopped : Bool
  deriving Repr, DecidableEq

def scan : List Call → Sweep
  | [] => ⟨[],false⟩
  | a::tail =>
    match a.result with
    | .absent => scan tail
    | .peekFailure => ⟨[],true⟩
    | .exception => ⟨[⟨a.index,a.primary,none⟩],true⟩
    | .code v =>
      let rest := scan tail
      ⟨⟨a.index,a.primary,some v⟩::rest.attempts,rest.stopped⟩

def one := 10^9

def clear (a : Amount) : Amount :=
  ⟨a.asset,0,false,if a.asset.native || a.asset.token then 0 else -100⟩

def castAsset (a : Amount) (target : Asset) : Amount := {a with asset := target}

def clamp (a : Amount) : Amount := if a.negative then clear a else a

def signed (a : Amount) : Int :=
  let n := Int.ofNat (a.mantissa * 10^(a.exponent + 100).toNat)
  if a.negative then -n else n

def cap (a b : Amount) := if signed a > signed b then b else a

def maximum (a : Amount) : Amount :=
  if a.asset.native then ⟨a.asset,9*10^18,false,0⟩ else
  if a.asset.token then ⟨a.asset,(2^63-1)/2,false,0⟩ else
  ⟨a.asset,(10^16-1)/2,false,80⟩

def allowed (x : Packet) (start : Amount) :=
  start.asset.token && start.asset.issuer == x.account

def gateway (x : Packet) : Bool :=
  !x.gets.asset.native && x.gets.asset.issuer != x.account

def passive (fixed on : Bool) (q : Nat) : Nat :=
  if on && !(fixed && q == 0) then (q + 2^64 - 1) % 2^64 else q

structure Price where
  gross : Amount
  quality : Nat
  deriving Repr, DecidableEq

def price (r : Rules) (x : Packet) (m : Math) (balance : Amount) (rate : Nat) :
    Option Price :=
  let own := m.quality x.pays x.gets
  if rate = one then some ⟨x.gets,own⟩ else
  match m.gross x.gets rate with
  | .ok raised =>
    let amount := castAsset raised x.gets.asset
    some ⟨amount,m.quality x.pays amount⟩
  | .exception => none
  | .overflow =>
    if x.gets.asset.token then
      if enabled r featureMPTokensV2.id then
        (m.ratio x.gets.mantissa rate).map fun a => ⟨balance,m.quality x.pays a⟩
      else none
    else if enabled r fixCleanup3_5_0.id then
      if own = 0 then some ⟨balance,own⟩ else
      match m.compose rate own with
      | .ok fee => some ⟨balance,fee⟩
      | .overflow => some ⟨balance,own⟩
      | .exception => none
    else none

def ask (r : Rules) (x : Packet) (balance : Amount) (p : Price) : Request :=
  let sell := flag x 0x80000
  ⟨if sell then maximum x.pays else x.pays,x.account,x.account,
    !x.gets.asset.native && !x.pays.asset.native,true,!(flag x 0x40000),true,sell,
    passive (enabled r fixCleanup3_5_0.id) (flag x 0x10000) p.quality,
    cap p.gross balance,x.domain⟩

structure Plan where
  request : Request
  rate : Nat
  allow : Bool
  deriving Repr, DecidableEq

def plan (r : Rules) (x : Packet) (m : Math) (f : Facts) : Except Int Plan := do
  let some start := f.start | throw 144
  let allow := allowed x start
  if !allow && !start.positive then throw 103
  let some rate := if gateway x then f.transfer else some one | throw 144
  let some quote := price r x m start rate | throw 144
  return ⟨ask r x start quote,rate,allow⟩

def unchanged (x : Packet) (code : Int) : Cross := ⟨code,x.pays,x.gets⟩

def scale (x : Packet) (m : Math) (rate : Nat) (z : Reply) : Option Cross := do
  let quality := m.quality x.pays x.gets
  if flag x 0x80000 then
    let net ← if rate = one then some z.actualIn else m.net z.actualIn rate
    let after ← m.minus x.gets (castAsset net x.gets.asset)
    let input := clamp (castAsset after x.gets.asset)
    let output ← m.sell input quality x.pays.asset
    return ⟨0,castAsset output x.pays.asset,input⟩
  else
    let after ← m.minus x.pays (castAsset z.actualOut x.pays.asset)
    let output := clamp (castAsset after x.pays.asset)
    let input ← m.buy output quality x.gets.asset
    return ⟨0,output,castAsset input x.gets.asset⟩

def residual (x : Packet) (m : Math) (f : Facts) (p : Plan) (z : Reply) : Cross :=
  if z.code ≠ 0 then unchanged x 0 else
  match f.finish with
  | none => unchanged x 144
  | some final =>
    if !p.allow && !final.positive then ⟨0,clear x.pays,clear x.gets⟩
    else (scale x m p.rate z).getD (unchanged x 144)

def invoke (x : Packet) (m : Math) (f : Facts) (p : Plan) : Result :=
  match f.response with
  | none => ⟨unchanged x 144,some p.request,[],[]⟩
  | some z =>
    let sweep := scan (calls z.removable)
    ⟨if sweep.stopped then unchanged x 144 else residual x m f p z,
      some p.request,sweep.attempts,z.removable.map Stale.index⟩

def run (r : Rules) (x : Packet) (m : Math) (f : Facts) : Result :=
  match plan r x m f with
  | .error c => ⟨unchanged x c,none,[],[]⟩
  | .ok p => invoke x m f p

def input (r : Rules) (x : Packet) (app : OfferDecision.Facts) : Packet :=
  let tick := OfferDecision.initial r x app
  {x with gets := tick.gets,pays := tick.pays}

def bind (r : Rules) (x : Packet) (m : Math) (f : Facts)
    (app : OfferDecision.Facts) : OfferDecision.Facts :=
  {app with flow := (run r (input r x app) m f).cross}

theorem initial (r : Rules) (x : Packet) (m : Math) (f : Facts) (app : OfferDecision.Facts) :
    OfferDecision.initial r x (bind r x m f app) = OfferDecision.initial r x app := rfl

end XRPL.Crossing
