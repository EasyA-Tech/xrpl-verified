import RouteDirect

open XRPL
open XRPL.RouteDirect

def b (n : Nat) := n == 1
def bit (z i : Nat) := z.testBit i
def n (v : Nat) := Int.ofNat v
def emit (v : Bool) := n v.toNat

def freeze (present line : Bool) (z : Nat) : XrpEndpoint.Freeze :=
  ⟨present,bit z 0,line,bit z 1,bit z 2,bit z 3,bit z 4,bit z 5,bit z 6,bit z 7,bit z 8⟩

def prefixSteps (p src : Nat) : List RouteBuild.Step :=
  match p with
  | 0 => []
  | 1 => [.xrp src false]
  | 2 => [.direct 5 src 19]
  | 3 => [.direct 40 src 19]
  | 4 => [.mpt 7 src 3 src]
  | _ => [.book (.issue 0 0) (.issue (if p == 7 then 20 else 19) (if p == 6 then 41 else src))]

def observe (mode src dst p m z l flags : Nat) (owed limit : Int) : List Int :=
  let c : Context := ⟨src,dst,19,prefixSteps p src,bit m 0,mode != 0⟩
  let side k : Sides := ⟨bit l k,bit l (k+1)⟩
  let line := if bit m 3 then some (Line.mk (side 0) (side 2) (bit m 6) owed limit) else none
  let incoming := if bit m 4 then some (side 4) else none
  let authorize holder issue : Int :=
    if holder == dst && issue == start c then (if bit flags 0 then 134 else 0)
    else if holder == src && issue == finish c then (if bit flags 1 then 135 else 0) else 144
  let f : Facts := ⟨bit m 1,bit m 5,line,incoming,freeze (bit m 2) (bit m 3) z,
    if bit m 9 then 145 else 0,bit m 7,bit m 8,authorize⟩
  let seen k a := if bit m k then [a] else []
  let (code,s) := check c f ⟨seen 12 (start c),seen 10 (start c),seen 11 (finish c)⟩
  let extra := if code == 0 then [emit (!c.crossing),n src,n dst] else []
  [n mode,code,emit (code == 0),emit (s.direct0.contains (start c)),
    emit (s.direct1.contains (finish c)),ripple c f] ++ extra

def replay (xs : List Int) : Option (List Int) := do
  let [_,mode,src,dst,p,m,z,l,flags,owed,limit] := xs | none
  return observe mode.toNat src.toNat dst.toNat p.toNat m.toNat z.toNat l.toNat flags.toNat owed limit

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid direct step observation {line}")
    IO.println (String.intercalate " " (values.map toString))
