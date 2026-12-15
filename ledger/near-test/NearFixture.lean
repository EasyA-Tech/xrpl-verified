import StepNear

open XRPL
open StepNear
open StepNearGrid

def encode (w : Word) : Nat :=
  if w.m < 2^52 then w.m else (w.e + 1) * 2^52 + (w.m - 2^52)

def probes (x y : Amount) : List Nat :=
  let n := diff x y
  let d := den x y
  if n == 0 || y.exponent < -20 || (x.exponent-y.exponent).natAbs > 1 then [0,0,0]
  else [encode (StepNearBinary.rounded n 1), encode (StepNearBinary.rounded d 1),
    encode (StepNearBinary.rounded (converted n) (converted d))]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let [a,e,b,f] := (line.splitOn " ").map String.toInt!
      | throw (IO.userError "bad input")
    let x : Amount := ⟨a,e⟩
    let y : Amount := ⟨b,f⟩
    if !(decide (a.natAbs < 10^16 ∧ -100 ≤ e ∧ e ≤ 80 ∧ b.natAbs < 10^16 ∧ -100 ≤ f ∧ f ≤ 80)) then
      throw (IO.userError "out of profile")
    let actual := checkNear x y
    if actual != eval binary x y then throw (IO.userError "binary64 decision mismatch")
    IO.println (String.intercalate " " ((actual.toNat :: probes x y).map toString))
