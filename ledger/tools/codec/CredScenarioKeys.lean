import CredScenario

/-! Evaluate the two key expressions used in CredScenario.tree. -/
open XRPL
def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 55+n)
def hex (xs : List Nat) :=
  xs.foldl (fun s x => (s.push (digit (x / 16))).push (digit (x % 16))) ""

#eval show IO Unit from do
  let a := List.ofFn (CredStore.address (.inl CredExample.index))
  let b := List.ofFn (CredStore.address (.inr CredScenario.doc))
  for bs in [a,b] do IO.println (hex (bs.map Fin.val))
  if a == b then throw (IO.userError "Equal fixture addresses")
