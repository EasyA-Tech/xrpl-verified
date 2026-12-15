import BridgeSignature

/-! Synthetic attestation fields, without public keys or signatures. -/
namespace XRPL.BridgeExport
open BridgeMessage (Message Tail wire)
open BridgeSignature (digest)

def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 55+n)
def hex (xs : List Nat) :=
  xs.foldl (fun s x => (s.push (digit (x / 16))).push (digit (x % 16))) ""

def shared (direction : Bool) : Tail :=
  ⟨2^159+1,0x11223344,direction,some 12345,some (2^160-1)⟩

def messages (direction : Bool) : List Message :=
  [⟨1,1000000,.claim none,shared direction⟩,
   ⟨0x89abcdef,1,.claim (some 70001),shared direction⟩,
   ⟨0x0123456789abcdef,987654321,.create 125 70001,shared direction⟩]

#eval show IO Unit from do
  for m in messages false ++ messages true do
    IO.println (hex (wire m))
    IO.println (hex ((List.ofFn (digest m)).map Fin.val))

end XRPL.BridgeExport
