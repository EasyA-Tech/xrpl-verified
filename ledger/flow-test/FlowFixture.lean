import FlowEngine

open XRPL
open XRPL.FlowRound (Request Quote Config Market)
open XRPL.FlowEngine (Fill)

structure Candidate where
  upper : Nat
  status : Nat
  pay : Nat
  get : Nat
  quality : Nat
  used : Nat
  inactive : Nat
  key : Nat
  clip : Nat
  deriving Inhabited

def parse : Nat → List Nat → Option (List Candidate)
  | 0,[] => some []
  | n+1,a::b::x::y::q::u::z::k::clip::xs => do
    return ⟨a,b,x,y,q,u,z,k,clip⟩ :: (← parse n xs)
  | _,_ => none

def opt (a : Nat) := if a == 0 then none else some a

def priceNear (a b : Nat) : Bool :=
  a == b || decide ((max a b - min a b)*10^7 < max a b)

def observe (c : Candidate) (limit : Nat) (r : Request) : Quote :=
  let ok := c.status == 1 || c.status == 2 || (c.status == 3 && r.serial > 1) ||
    (c.status == 4 && r.serial == 1)
  let inactive := c.inactive == 1 || (c.inactive == 2 && r.serial > 1)
  let x := if ok then min c.pay (r.maximum.getD c.pay) else 0
  let y := if ok && c.status != 1 then min c.get r.target else 0
  let v := (17*r.view+13*r.index+31*r.serial+47*r.multi.toNat+
    r.maximum.elim 0 (fun i => i%61+1)+r.target%97)%1000003+1
  let removed := if c.key == 0 then [] else [c.key,9,c.key+1]
  ⟨ok,⟨x,y⟩,v,removed,c.used,inactive,c.quality,priceNear c.quality limit⟩

def market (cs : List Candidate) (limit _ _ : Nat) : Market := {
  quality := fun i => opt cs[i]!.upper
  curve := fun i =>
    let cap := cs[i]!.clip
    if cap == 0 then none else
      some ⟨false,(fun q => some ⟨cap,cap-1,true,q%2 != 0⟩),fun _ _ => false⟩
  quote := fun r => observe cs[r.index]! limit r }

def funds (v k : Nat) :=
  20 + if k%7 == 2 then v%2 else if k%7 == 3 then v%3 else 0

def auth (v k side : Nat) : StrandSelectPrior.Auth :=
  ⟨true,false,true,!(k%7 == 4+side && v%2 == 0)⟩

def cleanup : FlowCleanup.Query := {
  old := fun v k => if k%7 == 0 then none else
    some ⟨k%7 == 1,funds 17 k,funds v k,auth v k 0,auth v k 1⟩
  erase := fun v k => if (k+v)%5 == 0 then v else (17*v+k)%1000003+1 }

def saveFields (x : Fill) : List Nat :=
  let r := x.request
  [r.serial,r.view,r.index,r.multi.toNat,r.maximum.isSome.toNat,r.maximum.getD 0,
   r.target,x.quote.amount.pay,x.quote.amount.get]

def replay (xs : List Nat) : Option (List Int) := do
  let _::_::flags::mode::target::kind::cap::part::limit::n::rest := xs | none
  let slots ← parse n rest
  let max := if kind == 0 then none else if kind == 1 then some (Int.ofNat cap) else some (-1)
  let how : FlowFinish.Mode := if mode == 0 then .payment else if mode == 1 then .buy else .sell
  let terms : FlowFinish.Terms :=
    ⟨target,FlowEngine.normalize max,part == 1,how,flags%2 == 1,opt limit⟩
  let c : Config := ⟨terms,flags/2%2 == 1,flags/4%2 == 1⟩
  let z := FlowEngine.execute c (market slots limit) cleanup 17 (List.range n)
  let r := FlowEngine.output terms z
  let s := z.state
  let data := [r.amount.pay,r.amount.get,r.sandbox.getD 0,r.permanent.length] ++ r.permanent ++
    [s.passes,s.considered,s.ledger.view,s.saved.length] ++ s.saved.reverse.flatMap saveFields
  return r.code :: data.map Int.ofNat

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := replay ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError s!"invalid flow observation {line}")
    IO.println (String.intercalate " " (result.map toString))
