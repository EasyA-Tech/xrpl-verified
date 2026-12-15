import OfferVectors

/-! Emit the synthetic Offer records, preimages and identifiers. -/
namespace XRPL.OfferExport
open OfferVectors

def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 55+n)
def hex (xs : List Nat) :=
  xs.foldl (fun s x => (s.push (digit (x / 16))).push (digit (x % 16))) ""

#eval show IO Unit from do
  for v in exportBytes do IO.println (hex v)

end XRPL.OfferExport
