import XrpEndpointLiquid

open XRPL
open XRPL.XrpEndpoint

def b (n : Nat) := n == 1
def bit (z i : Nat) := z.testBit i
def n (v : Nat) := Int.ofNat v
def emit (v : Bool) := n v.toNat

def freeze (present line : Bool) (z : Nat) : Freeze :=
  ⟨present,bit z 0,line,bit z 1,bit z 2,bit z 3,bit z 4,bit z 5,bit z 6,bit z 7,bit z 8⟩

def buildTest (a mask z : Nat) : List Int :=
  let c : Context := ⟨a,bit mask 0,bit mask 1,bit mask 2,bit mask 3,bit mask 4,
    bit mask 5,bit mask 6,0,bit mask 7,bit mask 8⟩
  let r := checked c (freeze (c.last && c.accountExists) c.line z)
  let extra := match r.step with
    | none => []
    | some s => [n (accounts s).1,n (accounts s).2,emit s.crossing,s.adjustment]
  [r.code,emit r.step.isSome,emit r.seen0,emit r.seen1] ++ extra

def movement (s : Step) (op funds request : Nat) (sent : Bool) (old : Option Nat) : List Int :=
  let (data,cache) := if op == 2 then
      let r := validate s funds request old
      ([emit r.1,n r.2,0],old)
    else
      let r := move s funds request sent old
      ([n r.1,n r.1,1,n (accounts s).1,n (accounts s).2,n (amount s funds request)],r.2)
  data ++ [emit cache.isSome,n (cache.getD 0)]

def replay (xs : List Int) : Option (List Int) := do
  let _::mode::tail := xs | none
  let result ← match mode,tail.map Int.natAbs with
    | 0,[a,mask,z] => some (buildTest a mask z)
    | 1,[src,dst,present,line,z] => some [checkFreeze src dst (freeze (b present) (b line) z)]
    | 2,[present,pseudo,sponsored,sa,owner,so,sg,balance,base,inc,_] =>
      let v : XrpEndpointLiquid.View :=
        ⟨b present,b pseudo,b sponsored,sa,owner,so,sg,balance,base,inc⟩
      some [n (XrpEndpointLiquid.liquid v (tail.getLast?.getD 0))]
    | 3,[cross,last,op,funds,request,sent,has,old] =>
      some (movement ⟨7,b last,b cross,0⟩ op funds request (b sent)
        (if b has then some old else none))
    | 4,[c,l,a,d,m,t] =>
      let x : Step := ⟨a,b l,b c,0⟩
      some [emit (XrpEndpoint.equal x ⟨t,b m,b d,0⟩),emit (paymentEqual x t)]
    | _,_ => none
  return mode :: result

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid XRP endpoint observation {line}")
    IO.println (String.intercalate " " (values.map toString))
