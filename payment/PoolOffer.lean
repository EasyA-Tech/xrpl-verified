import PoolSwap

/-! Typed AMM offers. Single-path limits recompute the swap. Multipath
    limits use a selected quality operation. Balances are nonnegative. -/
namespace XRPL.PoolOffer
open PoolSwap (Kind Amount integral cast times minus divided)
open IouAmount (Config Scale lt)

structure Pair where
  pay : Amount
  get : Amount
  deriving DecidableEq, Repr

structure Offer where
  ki : Kind
  ko : Kind
  owner : Nat
  amounts : Pair
  balances : Pair
  quality : Nat
  fee : Nat
  multi : Bool
  deriving DecidableEq, Repr

def fits (o : Offer) (u : Pair) :=
  !lt o.amounts.pay u.pay && !lt o.amounts.get u.get

def consume (o : Offer) (u : Pair) : Option (Bool × Bool) :=
  if fits o u then some (true,true) else none

abbrev CeilIn := Bool → Nat → Pair → Amount → Bool → Option Pair
abbrev CeilOut := Nat → Pair → Amount → Bool → Option Pair

def limitIn (s : Scale) (fixed : Bool) (o : Offer) (ofr : Pair) (cap : Amount) (up : Bool)
    (ceil : CeilIn) : Option Pair :=
  if o.multi then ceil fixed o.quality ofr cap (if fixed then up else true)
  else (PoolSwap.swapIn s o.ki o.ko o.balances.pay o.balances.get cap o.fee).map
    fun value => ⟨cap,value⟩

def limitOut (s : Scale) (o : Offer) (ofr : Pair) (cap : Amount) (up : Bool)
    (ceil : CeilOut) : Option Pair :=
  if o.multi then ceil o.quality ofr cap up
  else (PoolSwap.swapOut s o.ki o.ko o.balances.pay o.balances.get cap o.fee).map
    fun value => ⟨value,cap⟩

def sum (c : Config) (k : Kind) (a b : Amount) : Option Amount :=
  if k = .iou then (IouAmount.add c a b).toOption
  else if a.mantissa + b.mantissa > IouAmount.cap then none
  else some ⟨a.mantissa + b.mantissa,0⟩

def diff (c : Config) (k : Kind) (a b : Amount) : Option Amount :=
  if k = .iou then (IouAmount.sub c a b).toOption else some ⟨a.mantissa - b.mantissa,0⟩

def changed (c : Config) (o : Offer) (u : Pair) : Option Pair := do
  let x ← sum c o.ki o.balances.pay u.pay
  let y ← diff c o.ko o.balances.get u.get
  return ⟨x,y⟩

def product (c : Config) (v : Pair) :=
  times c (cast c v.pay) (cast c v.get)

def tolerance (c : Config) := cast c ⟨1,-7⟩
def relative (c : Config) (old fresh : Amount) :=
  lt (divided c (minus c old fresh) old) (tolerance c)

def passes (c : Config) (old fresh : Amount) :=
  !lt fresh old || relative c old fresh

def invariant (c : Config) (o : Offer) (u : Pair) : Option Bool :=
  if !fits o u then some false else
  (changed c o u).map fun v =>
    if v.get.mantissa < 0 then false
    else passes c (product c o.balances) (product c v)

inductive Curve
  | fixed (quality : Nat)
  | pool (balances : Pair) (fee : Nat)
  deriving DecidableEq, Repr

def curve (o : Offer) := if o.multi then Curve.fixed o.quality else .pool o.balances o.fee
def rates (pay _get : Nat) := (pay,1000000000)

theorem consumed {o : Offer} {u : Pair} :
    consume o u = some (true,true) ↔ fits o u = true := by simp [consume]

end XRPL.PoolOffer
