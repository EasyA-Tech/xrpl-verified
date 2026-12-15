import IouAmount

open XRPL.IouAmount

def profile (s r : Int) : Config :=
  let scale : Scale := match s with
    | 0 => .small | 1 => .legacy | 2 => .large320 | _ => .large330
  let mode : Mode := match r with
    | 0 => .nearest | 1 => .towardZero | 2 => .down | _ => .up
  ⟨scale,mode⟩

def encode (x : Amount) : List Int := [x.mantissa,x.exponent]

def evaluate (op : Int) (cfg : Config) (m e n k up : Int) : Except Error (List Int) := do
  let x ← make cfg m e
  if op == 0 then return 0 :: encode x
  if op == 4 then
    return 0 :: encode (← mulRatio cfg x n.toNat k.toNat (up == 1))
  let y ← make cfg n k
  if op == 3 then
    return [signum x,signum y,Int.ofNat (lt x y).toNat,Int.ofNat (x == y).toNat] ++ encode (neg x)
  return 0 :: encode (← if op == 1 then add cfg x y else sub cfg x y)

def replay (xs : List Int) : Option (List Int) := do
  let [_,op,s,r,m,e,n,k,up] := xs | none
  let values := match evaluate op (profile s r) m e n k up with
    | .error .division => [1]
    | .error .overflow => [2]
    | .ok data => data
  return op :: values

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid IOU observation {line}")
    IO.println (String.intercalate " " (values.map toString))
