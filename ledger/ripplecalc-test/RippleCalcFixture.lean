import RippleCalculate

open XRPL.RippleCalculate (Call Input)

open XRPL
open XRPL.FlowInterface
open XRPL.OfferCreate (Amount Asset)

def n (v : Nat) := Int.ofNat v
def bit (b : Bool) := n b.toNat
def opt (v : Nat) := if v == 0 then none else some v

def asset : Nat → Asset
  | 2 => .issue 3 31
  | 3 => .issue 4 32
  | 4 => .mpt 20 33
  | 5 => .mpt 21 34
  | 6 => .issue 3 32
  | 7 => .mpt 21 33
  | 8 => .mpt 20 34
  | _ => .issue 0 0

def value (a : Asset) (k : Nat) (neg : Bool) (e : Int) : Amount :=
  let iou := kind a == .iou
  ⟨a,k + (if iou && k != 0 then 10^15 else 0),neg,
    if iou then (if k == 0 then -100 else e) else 0⟩

def paths (p : Nat) : List (List Element) :=
  let x : List Element := [⟨some 114,none,none⟩,⟨none,some (.currency 19),some 81⟩]
  let y : List Element := [⟨none,some (.mpt 500),none⟩]
  [x,y].take p

def assetFields : Asset → List Int
  | .issue c i => [if c == 0 then 0 else 1,n c,n i]
  | .mpt s i => [2,n s,n i]

def amountFields (a : Amount) : List Int :=
  assetFields a.asset ++ [n a.mantissa,bit a.negative,a.exponent]

def optionFields {α : Type} (f : α → List Int) : Option α → List Int
  | none => [0]
  | some a => 1::f a

def elementFields (e : Element) : List Int :=
  let code : List Int := match e.asset with
    | none => [0,0]
    | some (.currency i) => [1,n i]
    | some (.mpt i) => [2,n i]
  [n (e.account.getD 0)] ++ code ++ [n (e.issuer.getD 0)]

def how : FlowFinish.Mode → Int
  | .payment => 0
  | .buy => 1
  | .sell => 2

def outputFields (r : Output) : List Int :=
  [r.code] ++ amountFields r.actualIn ++ amountFields r.actualOut ++
    [n r.view,n r.removable.length] ++ r.removable.map n

def capture (x : Packet) : List Int :=
  [17,n x.source,n x.destination] ++ amountFields x.deliver ++
    [bit x.defaultPath,bit x.partialPayment,bit x.ownerPays,how x.mode] ++
    optionFields (fun r => [n r]) x.threshold ++ optionFields amountFields x.sendMax ++
    optionFields (fun r => [n r]) x.domain ++ [n x.paths.length] ++
    x.paths.flatMap (fun p => n p.length :: p.flatMap elementFields)

def reply (a b outcome removed : Nat) : Option Output :=
  let rc : Int := match outcome with
    | 1 => 101
    | 2 => 128
    | 3 => -94
    | _ => 0
  let keys := if removed == 0 then [] else if removed == 1 then [21] else [9,21]
  if outcome == 4 then none else
    some ⟨rc,value (asset a) 103 false (-13),value (asset b) 71 false (-12),701,keys⟩

def replay (xs : List Nat) : Option (List Int) := do
  let [group,a,b,src,sign,opt,p,d,q,outcome,removed] := xs | none
  let z := opt-1
  let flags : Option Input := if opt == 0 then none else
    some ⟨z.testBit 0,z.testBit 1,z.testBit 2,z.testBit 3⟩
  let max := value (asset a) (if sign == 1 then 0 else 150) (sign == 0) (-14)
  let x : Call := ⟨max,value (asset b) 91 false (-14),src,51,paths p,
    if d == 0 then none else some (d-1),flags⟩
  let flow := fun _ : Packet => reply a b outcome removed
  let out := RippleCalculate.run 17 x q flow
  return [n group] ++ capture (RippleCalculate.packet x q) ++ outputFields out

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := replay ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError s!"invalid RippleCalc observation {line}")
    IO.println (String.intercalate " " (result.map toString))

