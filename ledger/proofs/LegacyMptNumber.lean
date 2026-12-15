import LegacyMptBalance
import IouAmountExample

/-! Older Rate2 and STAmount arithmetic, including the feature lookup used
inside STAmount::divide. Domain is nonnegative integral MPT amounts and
rates in [10^9,2^32). -/
namespace XRPL.LegacyMptNumber
open LegacyMpt LegacyMptSend
open MptEndpoint (one ceiling)
open IouAmount (Mode number floorLog increment cap)
open Activation (Rules enabled)
open AmendmentTable

structure Config where
  decimal : IouAmount.Config
  useNumber : Bool
  deriving DecidableEq, Repr

def large (r : Rules) : Bool :=
  enabled r featureSingleAssetVault.id || enabled r featureLendingProtocol.id ||
    enabled r featureMPTokensV2.id

def useGuards (r : Rules) : Bool :=
  large r || enabled r fixCleanup3_2_0.id || enabled r fixCleanup3_3_0.id

def scale (r : Rules) : IouAmount.Scale :=
  if !large r then .small else
  if enabled r fixCleanup3_3_0.id then .large330 else
  if enabled r fixCleanup3_2_0.id then .large320 else .legacy

def config (r : Rules) (mode : Mode) (inherited : Option Rules) : Config :=
  let v2 := if useGuards r then enabled r featureMPTokensV2.id else
    (inherited.map (fun t => enabled t featureMPTokensV2.id)).getD true
  ⟨⟨scale r,mode⟩,v2⟩

def external (m : Nat) (e : Int) : Nat × Int :=
  if m > cap then (m / 10,e+1) else (m,e)

def rounded (mode : Mode) (m : Nat) (e : Int) : Nat :=
  let d := 10^(-e).toNat
  let n := m*10^e.toNat
  n/d + (increment mode false (n/d) (IouAmount.guard (n%d) d false)).toNat

def integral (mode : Mode) (v : Nat × Int) : Option Nat :=
  let p := external v.1 v.2
  let n := rounded mode p.1 p.2
  if n > cap then none else some n

def times (c : IouAmount.Config) (a b : Nat × Int) : Nat × Int :=
  let n := number c false (a.1*b.1) (a.2+b.2) false
  number c false n.1 n.2 false

def multiply (c : Config) (a q : Nat) : Option Nat :=
  if q = one ∨ a = 0 then some a else
  let x := number c.decimal false a 0 false
  let y := number c.decimal false q (-9) false
  integral c.decimal.mode (times c.decimal x y)

def adjusted (a : Nat) : Nat := 15 - floorLog a

def quotient (a q : Nat) : Nat := a*10^(adjusted a)*10^17 / (q*10^6)

def legacyQuotient (mode : Mode) (a q : Nat) : Option Nat :=
  let v := quotient a q
  if v ≥ 2^64 then none else
  integral mode ((v+5)%2^64,-(adjusted a:Int)-2)

def divided (c : IouAmount.Config) (a b : Nat × Int) : Nat × Int :=
  let n := a.1 * 10^17
  let m := n / b.1
  let e := a.2 - b.2 - 17
  let r := n % b.1
  let t := r * 10^5
  let correction := t / b.1
  let v := c.scale != .small && r != 0
  let change := v && correction != 0
  let trailing := v && (c.scale == .large320 || c.scale == .large330) && t % b.1 != 0
  number c false (if change then m*10^5+correction else m)
    (if change then e-5 else e) trailing

def divide (c : Config) (a q : Nat) : Option Nat :=
  if q = one then some a else
  if q = 0 then none else
  if a = 0 then some 0 else
  if c.useNumber then
    let mode : IouAmount.Config := {c.decimal with mode := .nearest}
    let x := number mode false a 0 false
    let y := number mode false q (-9) false
    integral .nearest (divided mode x y)
  else legacyQuotient c.decimal.mode a q

def provide (c : Config) (x : Request) (f : Facts) : Facts :=
  {f with oldCost := multiply c x.want (rate x f),
          oldDelivery := divide c x.budget (rate x f)}

def complete (g : Gates) (c : Config) (x : Request) (s : Sheet) (f : Facts) : Outcome :=
  execute g x s (provide c x f) (fun n => multiply c n f.rate)

theorem provide_twice (c d : Config) (x : Request) (f : Facts) :
    provide c x (provide d x f) = provide c x f := rfl

end XRPL.LegacyMptNumber
