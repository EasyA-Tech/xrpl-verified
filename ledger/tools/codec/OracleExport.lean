import OracleVectors
import SHAHalf

/-! Print four canonical encodings, two signing inputs, the document keylet
    input, and three SHA-512Half results from synthetic data. -/
namespace XRPL.OracleExport
open OracleVectors

def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 55+n)
def hex (xs : List Nat) :=
  xs.foldl (fun s x => (s.push (digit (x / 16))).push (digit (x % 16))) ""

def digest (xs : List Nat) := (List.ofFn (SHAHalf.hash (TxMap.bytes xs))).map Fin.val

#eval show IO Unit from do
  for v in vectors do IO.println (hex v)
  for v in [OraclePacket.signing request, OraclePacket.signingDelete deletion,
      OracleKey.input owner request.tx.doc] do IO.println (hex (digest v))

end XRPL.OracleExport
