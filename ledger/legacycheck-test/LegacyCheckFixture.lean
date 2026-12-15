import LegacyMptNumber

open XRPL.LegacyMptNumber (multiply divide)

open XRPL.IouAmount

def profile (s r : Int) : Config :=
  let scale : Scale := match s with
    | 0 => .small | 1 => .legacy | 2 => .large320 | _ => .large330
  let mode : Mode := match r with
    | 0 => .nearest | 1 => .towardZero | 2 => .down | _ => .up
  ⟨scale,mode⟩

def emit (x : Option Nat) := (x.map Int.ofNat).getD (-1)

def replay (xs : List Int) : Option (List Int) := do
  let [group,s,r,use,a,q] := xs | none
  let c : XRPL.LegacyMptNumber.Config := ⟨profile s r,use == 1⟩
  return [group,emit (multiply c a.toNat q.toNat),emit (divide c a.toNat q.toNat)]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid rate observation {line}")
    IO.println (String.intercalate " " (values.map toString))
