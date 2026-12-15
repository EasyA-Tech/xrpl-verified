import Sandbox

open XRPL.Sandbox

def n (x : Nat) := Int.ofNat x
def pack (c : Counts) : List Int := [n c.owner,n c.sponsored,n c.sponsoring]
def counts (x y z : Int) : Counts := ⟨x.toNat,y.toNat,z.toNat⟩

def event : List Int → Option (Event × List Int)
  | 0::a::b::c::m::orig::rest => some (.iou a.toNat b.toNat c.toNat m.toNat orig,rest)
  | 1::a::b::s::i::m::h::orig::rest =>
    some (.mpt a.toNat b.toNat ⟨s.toNat,i.toNat⟩ m.toNat h.toNat orig,rest)
  | 2::s::i::m::orig::rest => some (.self ⟨s.toNat,i.toNat⟩ m.toNat orig,rest)
  | 3::a::x::y::z::i::j::k::rest => some (.owner a.toNat (counts x y z) (counts i j k),rest)
  | _ => none

def events : Nat → List Int → Option (List Event × List Int)
  | 0,xs => some ([],xs)
  | k+1,xs => do
    let (e,rest) ← event xs
    let (es,tail) ← events k rest
    return (e::es,tail)

def layers : Nat → List Int → Option (List Table)
  | 0,[] => some []
  | k+1,num::xs => do
    let (es,tail) ← events num.toNat xs
    let ts ← layers k tail
    return layer es :: ts
  | _,_ => none

def raw (t : Table) (a b c : Nat) (issue : Token) : List Int :=
  let line := match adjust t a b c,adjust t b a c with
    | some d,some r => [1,n d.debit,n r.debit,d.original]
    | _,_ => [0]
  let holder (x : Option Adjustment) : List Int :=
    match x with
    | none => [0]
    | some v => [1,n v.debit,v.original]
  let token := match t.tokens issue with
    | none => [0]
    | some v => [1,n v.credit,n v.selfDebit,v.original] ++ holder (v.holders a) ++ holder (v.holders b)
  line ++ token ++ match t.counts a with
    | none => [0]
    | some value => 1 :: pack value

def observations (a b c : Nat) (issue : Token) (x y : Int) (current : Counts)
    (top : Table) (ts : List Table) : List Int :=
  [iou ts a b c x,iou ts b a c (-x),n (mpt ts a issue y),n (mpt ts b issue y),
   n (mpt ts issue.issuer issue y),n (self ts issue y)] ++
    pack (owner ts a current) ++ pack (owner ts b current) ++ raw top a b c issue

def run (report : Table → List Table → List Int) : Nat → List Table → List Int
  | 0,_ | _,[] => []
  | _+1,[t] => report t [t]
  | depth+1,t::p::ts => report t (t::p::ts) ++ run report depth (combine p t :: ts)

def replay (xs : List Int) : Option (List Int) := do
  let _::d::a::b::c::s::i::x::y::u::v::w::input := xs | none
  let stack ← layers d.toNat input
  let sample := observations a.toNat b.toNat c.toNat ⟨s.toNat,i.toNat⟩ x y (counts u v w)
  return d :: run sample d.toNat stack

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid sandbox observation {line}")
    IO.println (String.intercalate " " (values.map toString))
