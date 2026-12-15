import FlowInterface
import OfferRate

namespace XRPL.RippleCalculate
open OfferCreate (Amount Asset)
open FlowInterface (Element Packet Output)

structure Input where
  partialPayment : Bool := false
  defaultPaths : Bool := true
  limitQuality : Bool := false
  isOpen : Bool := true
  deriving DecidableEq, Repr

structure Call where
  maximum : Amount
  deliver : Amount
  source : Nat
  destination : Nat
  paths : List (List Element)
  domain : Option Nat
  options : Option Input
  deriving DecidableEq, Repr

def same : Asset → Asset → Bool
  | .issue c _,.issue d _ => c == d
  | .mpt k i,.mpt l j => k == l && i == j
  | _,_ => false

def neg (x : Amount) := x.negative && x.mantissa != 0

def limit (x : Call) : Option Amount :=
  if !neg x.maximum || !same x.maximum.asset x.deliver.asset ||
      x.maximum.asset.issuer != x.source then some x.maximum else none

def threshold (x : Call) (rate : Nat) :=
  if (x.options.getD {}).limitQuality && x.maximum.positive then some rate else none

def packet (x : Call) (rate : Nat) : Packet :=
  let opt := x.options.getD {}
  ⟨x.deliver,x.source,x.destination,x.paths,opt.defaultPaths,opt.partialPayment,
    false,.payment,threshold x rate,limit x,x.domain⟩

def run (base : Nat) (x : Call) (rate : Nat) (flow : Packet → Option Output) : Output :=
  (flow (packet x rate)).getD (FlowInterface.failed base 144)

theorem success (base : Nat) (x : Call) (rate : Nat) (flow : Packet → Option Output) :
    (run base x rate flow).code = 0 ↔
      ∃ y, flow (packet x rate) = some y ∧ y.code = 0 := by
  unfold run
  cases flow (packet x rate) <;> simp [FlowInterface.failed]

end XRPL.RippleCalculate
