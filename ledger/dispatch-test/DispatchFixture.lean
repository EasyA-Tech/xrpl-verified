import FlowInterface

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

def queryFields (q : Query) : List Int :=
  [n q.base,n q.source,n q.destination] ++ assetFields q.deliver ++ [n (q.threshold.getD 0)] ++
    optionFields assetFields q.sendMax ++ [n q.paths.length] ++
    q.paths.flatMap (fun p => n p.length :: p.flatMap elementFields) ++
    [bit q.defaultPath,bit q.ownerPays,how q.mode,n q.ammSource,bit q.multi,n (q.domain.getD 0)]

def token : Kind → Int
  | .xrp => 0
  | .iou => 1
  | .mpt => 2

def jobFields (j : Job) : List Int :=
  let x := j.packet
  [n j.base,n j.slots.length] ++ j.slots.map n ++
    [token j.first,token j.last,bit j.multi,n x.deliver.mantissa,x.deliver.exponent,
     bit x.partialPayment,how x.mode,n (x.threshold.getD 0)] ++ optionFields amountFields x.sendMax

def outputFields (r : Output) : List Int :=
  [r.code] ++ amountFields r.actualIn ++ amountFields r.actualOut ++
    [n r.view,n r.removable.length] ++ r.removable.map n

def response (size engine removed : Nat) (j : Job) : Engine :=
  let rc : Int := match engine with
    | 1 => 101
    | 2 => 128
    | 3 => -395
    | _ => 0
  let pay := value j.input (if size == 0 then 0 else 103) (size == 2) (-13)
  let get := value j.output (if size == 0 then 0 else 71) (size == 3) (-12)
  let keys := if removed == 0 then [] else if removed == 1 then [21] else [9,21]
  ⟨rc,pay,get,some 701,keys⟩

def replay (xs : List Nat) : Option (List Int) := do
  let [group,src,dst,account,p,mask,m,q,d,neg,b,count,size,engine,removed] := xs | none
  let mode : FlowFinish.Mode := if m == 0 then .payment else if m == 1 then .buy else .sell
  let max := if src == 0 then none else some (value (asset src) 150 (neg == 1) (-14))
  let x : Packet := ⟨value (asset dst) 91 false (-14),account,51,paths p,mask%2 == 1,
    mask/2%2 == 1,mask/4%2 == 1,mode,opt q,max,opt d⟩
  let code : Int := match b with
    | 1 => -291
    | 2 => -290
    | 3 => 133
    | _ => 0
  let build : Build := ⟨code,(List.range count).map (fun k => k*2+7)⟩
  let out := FlowInterface.run 17 x (fun _ => build) (response size engine removed)
  let fields := if code == 0 then jobFields (job 17 x build.slots) else []
  return [n group] ++ queryFields (query 17 x) ++ [code] ++ fields ++ outputFields out

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := replay ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError s!"invalid dispatch observation {line}")
    IO.println (String.intercalate " " (result.map toString))
