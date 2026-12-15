import RouteBuild
import NativeWire
import PathSet

/-! Raw path fields, the zero-normalizing SerialIter constructor and
    the release serializer. The decoder leaves any following bytes. -/
namespace XRPL.PathField
open FlowInterface (Element PathAsset)
open NativeWire (getBE putBE)

abbrev Paths := List (List Element)

inductive Kind
  | absent | currency | mpt
  deriving Repr, DecidableEq

structure Flags where
  account : Bool
  kind : Kind
  issuer : Bool
  deriving Repr, DecidableEq

def kind : Option PathAsset → Kind
  | none => .absent
  | some (.currency _) => .currency
  | some (.mpt _) => .mpt

def flags (a : Element) : Flags := ⟨a.account.isSome,kind a.asset,a.issuer.isSome⟩

def code (f : Flags) :=
  (if f.account then 1 else 0) + (if f.issuer then 32 else 0) +
    match f.kind with
    | .absent => 0
    | .currency => 16
    | .mpt => 64

def tag (e : Element) := code (flags e)

def select (n : Nat) : Option Flags :=
  let f : Flags := ⟨n.testBit 0,if n.testBit 4 then .currency else
    if n.testBit 6 then .mpt else .absent,n.testBit 5⟩
  if n ≠ 0 ∧ code f = n then some f else none

def trim (x : Option Nat) := if x = some 0 then none else x
def construct (e : Element) : Element := ⟨trim e.account,e.asset,trim e.issuer⟩

def readNat (present : Bool) (bs : List Nat) : Option (Option Nat × List Nat) :=
  if present then (getBE 20 bs).map (fun x => (some x.1,x.2)) else some (none,bs)

def readAsset (k : Kind) (bs : List Nat) : Option (Option PathAsset × List Nat) :=
  match k with
  | .absent => some (none,bs)
  | .currency => (getBE 20 bs).map (fun x => (some (.currency x.1),x.2))
  | .mpt => (getBE 24 bs).map (fun x => (some (.mpt x.1),x.2))

def readFields (f : Flags) (bs : List Nat) : Option (Element × List Nat) := do
  let (a,b) ← readNat f.account bs
  let (v,c) ← readAsset f.kind b
  let (i,t) ← readNat f.issuer c
  return (⟨a,v,i⟩,t)

def putNat : Option Nat → List Nat
  | none => []
  | some n => putBE 20 n

def putAsset : Option PathAsset → List Nat
  | none => []
  | some (.currency c) => putBE 20 c
  | some (.mpt id) => putBE 24 id

def fields (e : Element) := putNat e.account ++ putAsset e.asset ++ putNat e.issuer

inductive Symbol
  | boundary
  | node (e : Element)
  deriving Repr, DecidableEq

def bytes : Symbol → List Nat
  | .boundary => [255]
  | .node e => tag e :: fields e

def stream (xs : List Symbol) := xs.flatMap bytes ++ [0]

def scan : Nat → List Nat → Option (List Symbol × List Nat)
  | 0,_ => none
  | _+1,[] => none
  | n+1,t::bs =>
    if t = 0 then some ([],bs)
    else if t = 255 then
      (scan n bs).map (fun z => (.boundary :: z.1,z.2))
    else do
      let f ← select t
      let (e,rest) ← readFields f bs
      let (xs,tail) ← scan n rest
      return (.node e :: xs,tail)

def separate (cur : List Element) : List Symbol → Option Paths
  | [] => if cur.isEmpty then none else some [cur]
  | .boundary::xs =>
    if cur.isEmpty then none else (separate [] xs).map (cur :: ·)
  | .node e::xs => separate (cur ++ [e]) xs

def join : Paths → List Symbol
  | [] => []
  | p::ps => p.map Symbol.node ++ (if ps.isEmpty then [] else .boundary :: join ps)

def encode (ps : Paths) := stream (join ps)

def read (bs : List Nat) : Option (Paths × List Nat) := do
  let (xs,tail) ← scan bs.length bs
  let ps ← separate [] xs
  return (ps,tail)

def normalize (ps : Paths) := ps.map (List.map construct)

def parse (bs : List Nat) := (read bs).map (fun z => (normalize z.1,z.2))

theorem identity (e : Element) : construct (construct e) = construct e := by
  simp only [construct,trim]; (repeat' split) <;> simp_all

theorem idempotent (ps : Paths) : normalize (normalize ps) = normalize ps := by
  simp [normalize,List.map_map,Function.comp_def,identity]

end XRPL.PathField
