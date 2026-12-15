import SignatureEncoding

/-! Offline encoding comparison. Every input is a synthetic byte pattern
    or an entry in the public release table. -/
namespace XRPL.EncodingFixture
open SignatureEncoding

def little (size n : Nat) : List Nat :=
  (List.range size).map fun i => (n >>> (8*i)) % 256

def digit (n : Nat) := Char.ofNat (if n < 10 then n + 48 else n + 87)
def hex (bs : List Nat) : String :=
  if bs.isEmpty then "-"
  else String.mk (bs.flatMap fun b => [digit (b/16),digit (b%16)])

def bit (v : Bool) : Nat := if v then 1 else 0

def runKey (xs : List Nat) : IO Unit :=
  IO.println s!"K {hex xs} {bit (FlightKey.weak xs)}"

def runEd (xs : List Nat) : IO Unit :=
  IO.println s!"E {hex xs} {bit (ed xs)}"

def runPart (xs : List Nat) : IO Unit :=
  let out := match part xs with
    | none => "none"
    | some (v,rest) => s!"{hex v}/{hex rest}"
  IO.println s!"P {hex xs} {out}"

def runPair (xs : List Nat) : IO Unit :=
  IO.println s!"C {hex xs} {classify xs}"

def keys : IO Unit := do
  for entry in FlightKey.points do runKey entry
  let prime := 2^255 - 19
  for high in [0,2^255] do
    for y in [2,255,prime-2] ++ (List.range 19).map (prime + ·) do
      runKey (237 :: little 32 (high+y))
  for n in [0,1,31,32,34,64] do runKey ((237 :: List.replicate n 0).take n)
  for tag in [0,2,3,255] do runKey (tag :: List.replicate 32 0)

def edCases : IO Unit := do
  let l := 2^252 + 27742317777372353535851937790883648493
  for n in [0,1,31,32,63,65,96] do runEd (List.replicate n 0)
  for byte in [0,170,255] do
    for s in [0,1,2^252,l-2,l-1,l,l+1,2^253,2^255,2^256-1] do
      runEd (List.replicate 32 byte ++ little 32 s)

def integers : IO Unit := do
  for x in [[],[2],[2,1],[3,1,1],[2,2,1],[2,1,0,128],[2,2,0,127],[2,2,0,128],
      [2,3,0,255,1,0,1],[2,33,1],[2,34] ++ List.replicate 34 1] do runPart x
  for n in [:256] do
    runPart ([2,n] ++ List.range' 1 35)
    runPart [2,2,n,65,129]

def field (xs : List Nat) := [2,xs.length] ++ xs
def envelope (xs : List Nat) := [48,xs.length] ++ xs

def pairs : IO Unit := do
  let g := groupOrder
  let fixed := fun n => (little 32 n).reverse
  let choices := [[1],[127],[0,128],[0],[128],[0,1],List.replicate 31 1,
    fixed (g/2),fixed (g/2+1),0 :: fixed (g-1),0 :: fixed g,0 :: fixed (g+1),
    List.replicate 33 1]
  for r in choices do
    for s in choices do
      runPair (envelope (field r ++ field s))
  let body := field [1] ++ field [2]
  for pattern in [[],[48],[48,0],envelope (field [1]),[49,6] ++ body,
      [48,5] ++ body,[48,7] ++ body,envelope (body ++ [0]),envelope (body ++ field [3]),
      envelope ([3,1,1] ++ field [2]),envelope (field [1] ++ [3,1,2]),
      envelope (field (List.replicate 34 1) ++ field [2]),
      envelope (List.replicate 71 1)] do
    runPair pattern

#eval show IO Unit from do
  keys
  edCases
  integers
  pairs

end XRPL.EncodingFixture
