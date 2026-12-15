import PathField
open XRPL.PathField

def replay (xs : List Nat) : Option (List Nat) := do
  let _::size::bs := xs | none
  guard (size == bs.length)
  match read bs,parse bs with
  | none,none => return [0]
  | some (raw,tail),some (ps,rest) =>
    let source := encode raw
    guard (source ++ tail == bs && rest == tail)
    let shaped := ps.flatMap (fun path => path.length :: path.map tag)
    let bytes := encode ps
    return [1,source.length,tail.length,ps.length] ++ shaped ++ [bytes.length] ++ bytes ++ tail
  | _,_ => none

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError s!"invalid path field observation {line}")
    IO.println (String.intercalate " " (values.map toString))
