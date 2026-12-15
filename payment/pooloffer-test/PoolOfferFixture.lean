import PoolOffer
open XRPL.PoolOffer
open XRPL

open XRPL.PoolSwap (Kind Amount)

open XRPL.IouAmount

def profile (s r : Int) : Config :=
  let scale : Scale := match s with
    | 0 => .small | 1 => .legacy | 2 => .large320 | _ => .large330
  let mode : Mode := match r with
    | 0 => .nearest | 1 => .towardZero | 2 => .down | _ => .up
  ⟨scale,mode⟩

def kind : Int → Kind
  | 0 => .xrp | 1 => .mpt | _ => .iou

def n (x : Nat) := Int.ofNat x
def bit (b : Bool) := n b.toNat
def exact (c : Config) (k : Kind) (x : Int) : PoolSwap.Amount :=
  if k == .iou then ((IouAmount.make c x 0).toOption).getD IouAmount.zero else ⟨x,0⟩

def emit : Option Pair → List Int
  | none => [0]
  | some a => [1,a.pay.mantissa,a.pay.exponent,a.get.mantissa,a.get.exponent]

def replay (xs : List Int) : Option (List Int) := do
  let [group,s,r,i,o,ai,ao,bi,bo,ci,co,q,fee,multi,fixed,up,throwing] := xs | none
  let c := profile s r
  let ki := kind i
  let ko := kind o
  let pair := fun a b => Pair.mk (exact c ki a) (exact c ko b)
  let v := pair ai ao
  let u := pair ci co
  let offer : Offer := ⟨ki,ko,42,v,pair bi bo,q.toNat,fee.toNat,multi != 0⟩
  let ceilIn : CeilIn := fun strict rate ofr cap roundUp =>
    if throwing != 0 then none else
    some ⟨cap,if !strict then exact c ko (n rate + 1)
      else if roundUp then ofr.get else exact c ko (n rate)⟩
  let ceilOut : CeilOut := fun rate ofr cap roundUp =>
    if throwing != 0 then none else some ⟨if roundUp then ofr.pay else exact c ki (n rate),cap⟩
  let left := limitIn c.scale (fixed != 0) offer v u.pay (up != 0) ceilIn
  let right := limitOut c.scale offer v u.get (up != 0) ceilOut
  let inv := ((invariant c offer u).map bit).getD (-1)
  let spent := consume offer u
  let tag := match curve offer with
    | .fixed quality => [1,n quality]
    | .pool _ t => [0,n t]
  let rate := rates 1000000123 1000000456
  return [group] ++ tag ++ [n rate.1,n rate.2] ++ emit left ++ emit right ++
    [inv,bit spent.isSome,bit (spent.any Prod.fst),bit (spent.any Prod.snd)]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid pool offer case {line}")
    IO.println (String.intercalate " " (values.map toString))
