import GateDispatch

/-! OfferCreate on decoded amounts, flags and supplied view observations. -/
namespace XRPL.OfferCreate
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 featurePermissionedDEX fixCleanup3_2_0
  fixCleanup3_4_0 fixCleanup3_5_0)
open CommonFlight (first)

inductive Asset
  | issue (currency issuer : Nat)
  | mpt (sequence issuer : Nat)
  deriving DecidableEq, Repr

def Asset.issuer : Asset → Nat
  | .issue _ a | .mpt _ a => a

def Asset.native : Asset → Bool
  | .issue c _ => c == 0
  | .mpt .. => false

def Asset.token : Asset → Bool
  | .issue .. => false
  | .mpt .. => true

def Asset.bad : Asset → Bool
  | .issue c _ => c == 0x5852500000000000
  | .mpt _ a => a == 0

def Asset.same (a b : Asset) : Bool :=
  (a.native && b.native) || decide (a = b)

structure Amount where
  asset : Asset
  mantissa : Nat
  negative : Bool := false
  exponent : Int := 0
  deriving DecidableEq, Repr

def Amount.legal (a : Amount) : Bool := !a.asset.native || decide (a.mantissa ≤ 10^17)
def Amount.positive (a : Amount) : Bool := !a.negative && a.mantissa != 0
def Amount.issuerOK (a : Amount) : Bool := a.asset.native == (a.asset.issuer == 0)

structure Packet where
  account : Nat
  flags : Nat
  pays : Amount
  gets : Amount
  domain : Option Nat := none
  expiration : Option Nat := none
  cancel : Option Nat := none
  deriving DecidableEq, Repr

structure Accept where
  issuerExists : Bool := true
  requireAuth : Bool := false
  disallowIncoming : Bool := false
  amm : Bool := false
  lp : Int := 0
  line : Bool := false
  lowAuth : Bool := false
  highAuth : Bool := false
  lowDeep : Bool := false
  highDeep : Bool := false
  mptAuth : Int := 0
  mptFrozen : Int := 0
  deriving DecidableEq, Repr

structure Facts where
  sequence : Option Nat
  frozenPays : Int := 0
  frozenGets : Int := 0
  funded : Bool := true
  close : Nat := 0
  retry : Bool := false
  accept : Accept := {}
  domainOwner : Option Nat := none
  validDomain : Int := 0
  inDomain : Bool := false
  tradePays : Int := 0
  tradeGets : Int := 0
  deriving DecidableEq, Repr

def maxSpend (x : Packet) : Int :=
  if x.gets.asset.native then
    if x.gets.negative then -Int.ofNat x.gets.mantissa else Int.ofNat x.gets.mantissa
  else 0

def extra (r : Rules) (x : Packet) : Bool :=
  (x.domain.isNone || enabled r featurePermissionedDEX.id) &&
  (enabled r featureMPTokensV2.id || (!x.pays.asset.token && !x.gets.asset.token))

def mask (r : Rules) : Nat := if enabled r featurePermissionedDEX.id then 0x3fe0ffff else 0x3ff0ffff

def flag (x : Packet) (n : Nat) : Bool := x.flags &&& n != 0

def tests (r : Rules) (x : Packet) : List Int := [
  if flag x 0x100000 && x.domain.isNone then -276 else 0,
  if enabled r fixCleanup3_2_0.id && x.domain == some 0 then -299 else 0,
  if flag x 0x20000 && flag x 0x40000 then -276 else 0,
  if x.expiration == some 0 then -296 else 0,
  if x.cancel == some 0 then -283 else 0,
  if !x.pays.legal || !x.gets.legal then -298 else 0,
  if x.pays.asset.native && x.gets.asset.native then -292 else 0,
  if !x.pays.positive || !x.gets.positive then -292 else 0,
  if x.pays.asset.same x.gets.asset then -275 else 0,
  if x.pays.asset.bad || x.gets.asset.bad then -297 else 0,
  if !x.pays.issuerOK || !x.gets.issuerOK then -294 else 0]

def flight (r : Rules) (x : Packet) : Int := first (tests r x)

def retryCode (retry : Bool) (code : Int) : Int :=
  if !retry then code else if code = 135 then -94 else if code = 134 then -95 else code

def iouTests (r : Rules) (retry : Bool) (account issuer : Nat) (a : Accept) : List Int :=
  let auth := if account > issuer then a.lowAuth else a.highAuth
  [if enabled r fixCleanup3_4_0.id && a.disallowIncoming && !a.line then retryCode retry 135 else 0,
   if a.requireAuth && !a.line then retryCode retry 135 else 0,
   if a.requireAuth && !auth then retryCode retry 134 else 0,
   if enabled r fixCleanup3_5_0.id && a.amm then retryCode retry a.lp else 0,
   if a.line && (a.lowDeep || a.highDeep) then 137 else 0]

def accept (r : Rules) (retry : Bool) (account : Nat) (asset : Asset) (a : Accept) : Int :=
  if !a.issuerExists then (if retry then -96 else 133) else
  if asset.issuer = account then 0 else
  match asset with
  | .issue _ issuer => first (iouTests r retry account issuer a)
  | .mpt .. => first [a.mptAuth,a.mptFrozen]

def domainCheck (r : Rules) (x : Packet) (f : Facts) : Int :=
  if x.domain.isNone then 0 else
  if enabled r fixCleanup3_4_0.id then
    match f.domainOwner with
    | none => 139
    | some owner => if owner = x.account ∨ f.validDomain = 0 ∨ f.validDomain = 148 then 0 else 139
  else if f.inDomain then 0 else 139

def bypass (x : Packet) : Bool := x.gets.asset.token && x.gets.asset.issuer == x.account

def checks (r : Rules) (x : Packet) (f : Facts) (seq : Nat) : List Int := [
  f.frozenPays, f.frozenGets,
  if !bypass x && !f.funded then 103 else 0,
  if x.cancel.any (fun n => decide (seq ≤ n)) then -283 else 0,
  if x.expiration.any (fun n => decide (n ≤ f.close)) then 148 else 0,
  if !x.pays.asset.native then accept r f.retry x.account x.pays.asset f.accept else 0,
  domainCheck r x f, f.tradePays, f.tradeGets]

def claim (r : Rules) (x : Packet) (f : Facts) : Int :=
  match f.sequence with
  | none => -96
  | some seq => first (checks r x f seq)

theorem missing {r : Rules} {x : Packet} {f : Facts} (absent : f.sequence = none) :
    claim r x f = -96 := by simp [claim,absent]


end XRPL.OfferCreate
