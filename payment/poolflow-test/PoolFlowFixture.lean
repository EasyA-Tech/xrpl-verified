import PoolFlow
open XRPL.PoolFlow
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

def enc (a : Pair) := [a.pay.mantissa,a.pay.exponent,a.get.mantissa,a.get.exponent]

def replay (xs : List Int) : Option (List Int) := do
  let [group,s,r,i,o,ai,ao,bi,bo,fee,steps,actions,clob,q,rule,multi,fixed,near] := xs | none
  let cfg := profile s r
  let ki := kind i
  let ko := kind o
  let pair := fun a b => Pair.mk (exact cfg ki a) (exact cfg ko b)
  let b := pair bi bo
  let p : Pool := ⟨ki,ko,42,fee.toNat,pair ai ao⟩
  let f : Facts := ⟨cfg,fixed != 0,(fun a => if a = b then 100 else q.toNat),
    (fun _ _ => near != 0),fun _ _ _ => match rule with
    | 0 => some none
    | 3 => some (some (pair 5 8))
    | 4 => some (some (pair 0 8))
    | 5 => some (some (pair 5 0))
    | _ => none⟩
  let c : Context := ⟨17,multi != 0,false,steps.toNat⟩
  let a := actions.toNat
  let c := if a.testBit 0 then mark c else c
  let c := if a.testBit 1 then mark c else c
  let c := if a.testBit 2 then PoolFlow.clear c else c
  let c := if a.testBit 3 then update c else c
  let c := if a.testBit 4 then mark c else c
  let fields := match PoolFlow.get p c f b (if clob = 0 then none else some clob.toNat) with
    | none => [-1]
    | some none => [0]
    | some (some z) => [1,n z.owner,n z.fee,bit z.multi] ++ enc z.amounts ++ enc z.balances ++ [n z.quality]
  return [group,n c.account,bit c.multi,n c.iters,bit (reached c)] ++ fields ++
    [n (update c).iters,n (update (update c)).iters]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid pool flow case {line}")
    IO.println (String.intercalate " " (values.map toString))
