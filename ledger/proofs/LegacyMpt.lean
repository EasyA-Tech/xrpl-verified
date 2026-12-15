import Activation
import MptEndpointAmount

/-! Payment.cpp 685–794. Only the legacy direct MPT branch.
Inputs are observed once per helper, on the designated view. -/
namespace XRPL.LegacyMpt
open MptEndpoint (one ceiling ceil floor)

structure Gates where
  cleanup : Bool
  delivered : Bool
  deriving DecidableEq, Repr

def ofRules (r : Activation.Rules) : Gates :=
  ⟨Activation.enabled r AmendmentTable.fixCleanup3_5_0.id,
   Activation.enabled r AmendmentTable.fixMPTDeliveredAmount.id⟩

structure Request where
  source : Nat
  destination : Nat
  issuer : Nat
  want : Nat
  budget : Nat
  minimum : Option Nat
  allowPartial : Bool
  deriving DecidableEq, Repr

structure Facts where
  sourceAuth : Int := 0
  destinationAuth : Int := 0
  transfer : Int := 0
  deposit : Int := 0
  frozen : Bool := false
  rate : Nat := one
  oldCost : Option Nat := none
  oldDelivery : Option Nat := none
  send : Nat → Int := fun _ => 0

structure Result where
  code : Int
  threw : Bool
  attempted : Option Nat
  applied : Bool
  delivered : Option Nat
  deriving DecidableEq, Repr

def holders (x : Request) : Bool := x.source != x.issuer && x.destination != x.issuer

def rate (x : Request) (f : Facts) : Nat := if holders x then f.rate else one

def gate (x : Request) (f : Facts) : Int :=
  if f.sourceAuth ≠ 0 then f.sourceAuth
  else if f.destinationAuth ≠ 0 then f.destinationAuth
  else if f.transfer ≠ 0 then f.transfer
  else if f.deposit ≠ 0 then f.deposit
  else if holders x && f.frozen then 192 else 0

inductive Quote where
  | exception
  | failed
  | deliver (n : Nat)
  deriving DecidableEq, Repr

def required (want q : Nat) : Option Nat :=
  let n := ceil want q
  if ceiling < n then none else some n

def fixed (x : Request) (q : Nat) : Quote :=
  let exceeds := match required x.want q with
    | none => true
    | some n => decide (x.budget < n)
  if x.allowPartial && exceeds then
    let a := floor x.budget q
    if a = 0 then .failed else .deliver a
  else if exceeds then .failed else .deliver x.want

def old (x : Request) (f : Facts) : Quote :=
  match f.oldCost with
  | none => .exception
  | some n =>
    if x.allowPartial && decide (x.budget < n) then
      match f.oldDelivery with
      | none => .exception
      | some a => .deliver a
    else if x.budget < n then .failed else .deliver x.want

def enough (x : Request) (n : Nat) : Bool :=
  match x.minimum with
  | some m => decide (m ≤ n)
  | none => true

def quote (g : Gates) (x : Request) (f : Facts) : Quote :=
  match (if g.cleanup then fixed x (rate x f) else old x f) with
  | .deliver n => if enough x n then .deliver n else .failed
  | other => other

def stop (code : Int) : Result := ⟨code,false,none,false,none⟩

def finish (g : Gates) (x : Request) (n : Nat) (code : Int) : Result :=
  if code = 0 then
    ⟨0,false,some n,true,if g.delivered && n != x.want then some n else none⟩
  else
    ⟨if code = 159 ∨ code = 128 then 101 else code,false,some n,false,none⟩

def run (g : Gates) (x : Request) (f : Facts) : Result :=
  if gate x f ≠ 0 then stop (gate x f) else
  match quote g x f with
  | .exception => ⟨0,true,none,false,none⟩
  | .failed => stop 101
  | .deliver n => finish g x n (f.send n)

theorem issuer_rate (x : Request) (f : Facts)
    (h : x.source = x.issuer ∨ x.destination = x.issuer) : rate x f = one := by
  rcases h with h|h <;> simp [rate,holders,h]

end XRPL.LegacyMpt
