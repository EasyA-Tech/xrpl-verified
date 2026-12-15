import PoolSwap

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

def emit (x : Option XRPL.PoolSwap.Amount) :=
  match x with
  | none => [(-1 : Int),0]
  | some a => [a.mantissa,a.exponent]

def replay (xs : List Int) : Option (List Int) := do
  let [group,op,s,r,i,o,am,ae,bm,be,xm,xe,t] := xs | none
  let c := profile s r
  let ki := kind i
  let ko := kind o
  let a : XRPL.PoolSwap.Amount := ⟨am,ae⟩
  let b : XRPL.PoolSwap.Amount := ⟨bm,be⟩
  let x : XRPL.PoolSwap.Amount := ⟨xm,xe⟩
  let output := match op with
    | 0 => XRPL.PoolSwap.swapIn c.scale ki ko a b x t.toNat
    | 1 => XRPL.PoolSwap.swapOut c.scale ki ko a b x t.toNat
    | 2 => XRPL.PoolSwap.scaleBy c ki a 25 (-5) .up
    | 3 => XRPL.PoolSwap.scaleBy c ki a 99 (-2) .down
    | _ => XRPL.PoolSwap.scaleFib c ki a xm.toNat
  return group :: emit output

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid pool swap case {line}")
    IO.println (String.intercalate " " (values.map toString))
