import PauseRule
open XRPL.PauseRule

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected fixture name")
  let lines ← IO.FS.lines path
  for line in lines do
    match (line.trim.splitOn " ").map String.toNat! with
    | [n,q,p,a,_,_] =>
        let v := middle .separate n q p a
        let f := middle .fused n q p a
        IO.println s!"{n} {q} {p} {a} {v.toNat} {f.toNat}"
    | _ => throw (IO.userError "bad observation")
