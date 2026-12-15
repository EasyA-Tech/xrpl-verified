import FlowInterface

/-! Payment::doApply. Observed accounts are projections after fee charging
    and any domain work. Reserve is observed after a potential creation. -/
namespace XRPL.ApplyPayment
open OfferCreate (Amount)
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_4_0 featureMPTokensV2)

structure Packet where
  account : Nat
  destination : Nat
  amount : Amount
  sendMax : Option Amount := none
  deliverMin : Option Amount := none
  paths : Option (List (List FlowInterface.Element)) := none
  domain : Option Nat := none
  flags : Nat := 0
  fee : Int := 0
  payer : Nat
  deriving DecidableEq, Repr

structure Account where
  balance : Int := 0
  sequence : Nat := 0
  sponsor : Option Nat := none
  sponsoring : Nat := 0
  pseudo : Bool := false
  spent : Bool := false
  deriving DecidableEq, Repr

structure Facts where
  src : Option Account := none
  dst : Option Account := none
  sequence : Nat := 0
  owner : Option Nat := none
  senderErr : Int := 0
  destinationErr : Int := 0
  preFee : Int := 0
  reserve : Int := 0
  base : Int := 0
  preauth : Int := 0
  deriving DecidableEq, Repr

inductive Route
  | ripple | legacy | native
  deriving DecidableEq, Repr

structure Prefix where
  code : Int
  src : Option Account
  dst : Option Account
  cleanup : List Nat
  sponsored : Bool
  inserted : Bool
  updated : Bool
  route : Route
  deriving DecidableEq, Repr

structure Result where
  code : Int
  src : Option Account
  dst : Option Account
  checked : Bool
  deriving DecidableEq, Repr

def maxSource (x : Packet) : Amount :=
  match x.sendMax with
  | some m => m
  | none =>
    match x.amount.asset with
    | .mpt .. => x.amount
    | .issue c _ => if c = 0 then x.amount else {x.amount with asset := .issue c x.account}

def partialAllowed (x : Packet) := x.flags &&& 0x20000 != 0
def defaultAllowed (x : Packet) := x.flags &&& 0x10000 == 0
def limitQuality (x : Packet) := x.flags &&& 0x40000 != 0
def sponsor (x : Packet) := x.flags &&& 0x80000 != 0

def route (r : Rules) (x : Packet) : Route :=
  if (x.paths.isSome || x.sendMax.isSome || !x.amount.asset.native) &&
      (!x.amount.asset.token || enabled r featureMPTokensV2.id) then .ripple
  else if x.amount.asset.token then .legacy else .native

def required (r : Rules) (x : Packet) := x.domain.isSome && enabled r fixCleanup3_4_0.id

def clean (r : Rules) (x : Packet) (f : Facts) : Int × List Nat :=
  if !required r x then (0,[]) else
  match f.owner with
  | none => (144,[])
  | some a =>
    let sender := x.account != a
    let dest := x.destination != a && x.account != x.destination
    let err := if sender then f.senderErr else 0
    (if err != 0 then err else if dest then f.destinationErr else 0,
      (if sender then [x.account] else []) ++ (if dest then [x.destination] else []))

def create (x : Packet) (f : Facts) (p : Prefix) : Prefix :=
  let fresh : Account := {sequence := f.sequence}
  if !sponsor x then {p with dst := some fresh, inserted := true} else
  match f.src with
  | none => {p with code := -192}
  | some s =>
    if s.sponsoring = 2^32 - 1 then {p with code := 144}
    else {p with
      src := some {s with sponsoring := s.sponsoring + 1},
      dst := some {fresh with sponsor := some x.account}, inserted := true, sponsored := true}

def prepare (r : Rules) (x : Packet) (f : Facts) : Prefix :=
  let c := clean r x f
  let p : Prefix := ⟨c.1,f.src,f.dst,c.2,false,false,false,route r x⟩
  if c.1 != 0 then p else
  if f.dst.isSome then {p with updated := true} else create x f p

def drops (x : Packet) : Int :=
  if x.amount.negative then -Int.ofNat x.amount.mantissa else Int.ofNat x.amount.mantissa

def minimum (x : Packet) (f : Facts) : Int :=
  if x.payer = x.account then max f.reserve x.fee else f.reserve

def guard (x : Packet) (f : Facts) (d : Account) := drops x > f.base || d.balance > f.base

def transfer (x : Packet) (f : Facts) (s d : Account) : Result :=
  if f.preFee < drops x + minimum x f then ⟨104,some s,some d,false⟩ else
  if d.pseudo then ⟨139,some s,some d,false⟩ else
  let check := guard x f d
  if check && f.preauth != 0 then ⟨f.preauth,some s,some d,true⟩ else
  ⟨0,some {s with balance := s.balance - drops x},
    some {d with balance := d.balance + drops x, spent := false},check⟩

def direct (x : Packet) (f : Facts) (p : Prefix) : Result :=
  match p.src,p.dst with
  | some s,some d => transfer x f s d
  | _,_ => ⟨-192,p.src,p.dst,false⟩

theorem explicit {x : Packet} {m : Amount} (h : x.sendMax = some m) :
    maxSource x = m := by simp [maxSource,h]

end XRPL.ApplyPayment
