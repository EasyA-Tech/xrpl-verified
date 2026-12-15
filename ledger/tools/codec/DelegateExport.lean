import DelegateVectors

/-! Print the four rows, three namespace preimages and their SHA-512Half digests. -/
namespace XRPL.DelegateExport
open DelegateVectors

def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 55+n)
def hex (xs : List Nat) :=
  xs.foldl (fun s x => (s.push (digit (x / 16))).push (digit (x % 16))) ""

#eval show IO Unit from do
  for v in vectors do IO.println (hex v)
  for k in keys do IO.println (hex ((List.ofFn (DelegateKey.key SHAHalf.hash k)).map Fin.val))

end XRPL.DelegateExport
