import PaymentBranch
import ApplyPayment
import LegacyMpt

/-! Compose destination preparation with the three mutually exclusive
    Payment branches. All effects are provisional until the transactor
    applies its disposition, fee policy, and invariant checks. -/
namespace XRPL.PaymentApply
open ApplyPayment (Packet Prefix prepare direct partialAllowed defaultAllowed limitQuality maxSource)
open Activation (Rules)
open OfferCreate (Amount)

structure Facts where
  common : ApplyPayment.Facts
  legacy : LegacyMpt.Facts
  paths : PaymentBranch.Facts

structure Result where
  prepared : Prefix
  code : Int
  threw : Bool
  delivered : Option Amount
  ripple : Option PaymentBranch.Result
  legacy : Option LegacyMpt.Result
  native : Option ApplyPayment.Result
  deriving DecidableEq, Repr

def call (x : Packet) (isOpen : Bool) : RippleCalculate.Call :=
  ⟨maxSource x,x.amount,x.account,x.destination,x.paths.getD [],x.domain,
    some ⟨partialAllowed x,defaultAllowed x,limitQuality x,isOpen⟩⟩

def request (x : Packet) : LegacyMpt.Request :=
  ⟨x.account,x.destination,x.amount.asset.issuer,x.amount.mantissa,(maxSource x).mantissa,
    x.deliverMin.map Amount.mantissa,partialAllowed x⟩

def legacyAmount (x : Packet) (n : Nat) : Amount := ⟨x.amount.asset,n,false,0⟩

def execute (r : Rules) (x : Packet) (f : Facts) (p : Prefix) : Result :=
  if p.code ≠ 0 then ⟨p,p.code,false,none,none,none,none⟩
  else match p.route with
    | .ripple =>
      let z := PaymentBranch.run f.paths (call x f.paths.isOpen) x.deliverMin
      ⟨p,z.code,z.threw,z.delivered,some z,none,none⟩
    | .legacy =>
      let z := LegacyMpt.run (LegacyMpt.ofRules r) (request x) f.legacy
      ⟨p,z.code,z.threw,z.delivered.map (legacyAmount x),none,some z,none⟩
    | .native =>
      let z := direct x f.common p
      ⟨p,z.code,false,none,none,none,some z⟩

def run (r : Rules) (x : Packet) (f : Facts) := execute r x f (prepare r x f.common)

def Accepted (z : Result) := z.threw = false ∧ z.code = 0

theorem prepared (r : Rules) (x : Packet) (f : Facts) :
    (run r x f).prepared = prepare r x f.common := by
  unfold run execute
  split
  · rfl
  split <;> rfl

end XRPL.PaymentApply
