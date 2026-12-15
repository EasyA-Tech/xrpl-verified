import OracleKey
import OraclePacket

/-! Synthetic OracleSet, OracleDelete and ledger bytes for codec comparisons. -/
namespace XRPL.OracleVectors

open OracleRecord (Record)
open OraclePacket (Set Delete)

def owner : Nat := 0x0102030405060708090a0b0c0d0e0f1011121314
def usd : Nat := 0x555344 * 2^40
def eur : Nat := 0x455552 * 2^40

def previous : Record :=
  ⟨0,90210,0x0123456789abcdef,
   ⟨owner,none,1700000000,[97,98,99],some [120,121,122],[70,88],
    [⟨usd,eur,some 150,some 2⟩,⟨0,usd,some 42,some 1⟩,⟨eur,0,some 9,none⟩],7⟩⟩

def auth : OraclePacket.Auth := ⟨1234,12,0xed :: List.replicate 32 2,List.replicate 64 3⟩

def request : Set :=
  ⟨auth,⟨owner,759,1700000010,some [97,98,99],some [115,114,99],some [70,88],
    [⟨usd,eur,none,none⟩,⟨0,usd,some (2^64-1),some 20⟩,⟨0,eur,some 0,none⟩]⟩⟩

def deletion : Delete := ⟨{auth with seq := auth.seq + 1},owner,759⟩
def flags : OracleApply.Facts := ⟨true,true,true,none,true⟩
def current : List OracleSeries.Entry :=
  [⟨0,eur,some 0,none⟩,⟨0,usd,some (2^64-1),some 20⟩,⟨eur,0,none,none⟩]

def updated : Record :=
  ⟨0,90211,0x123456,
   ⟨owner,some 759,1700000010,[97,98,99],some [115,114,99],[70,88],current,7⟩⟩

def vectors := [
  OracleRecord.encode previous, OracleRecord.encode updated,
  OraclePacket.encode request, OraclePacket.signing request,
  OraclePacket.encodeDelete deletion, OraclePacket.signingDelete deletion,
  OracleKey.input owner request.tx.doc]

theorem previous_roundtrip :
    OracleRecord.decode (OracleRecord.encode previous) = some previous :=
  OracleRecord.decode_encode (by decide)

theorem updated_roundtrip :
    OracleRecord.decode (OracleRecord.encode updated) = some updated :=
  OracleRecord.decode_encode (by decide)

theorem request_roundtrip :
    OraclePacket.decode (OraclePacket.encode request) = some request :=
  OraclePacket.decode_iff.mpr ⟨by decide,rfl⟩

theorem deletion_roundtrip :
    OraclePacket.decodeDelete (OraclePacket.encodeDelete deletion) = some deletion :=
  OraclePacket.decode_delete_iff.mpr ⟨by decide,rfl⟩

theorem updated_values : updated.row.doc = some 759 ∧ updated.row.uri = some [115,114,99] ∧
    updated.row.data =
      [⟨0,eur,some 0,none⟩,⟨0,usd,some (2^64-1),some 20⟩,⟨eur,0,none,none⟩] := by decide

theorem resulting :
    OracleSeries.update previous.row.data request.tx.data = current := by
  apply List.Perm.eq_of_sorted (fun _ _ _ _ h k => by omega)
    (OracleSeries.update_order _ _) (show OracleSeries.Ordered current by
      unfold OracleSeries.Ordered; decide)
  exact OracleSeries.sort_perm current

theorem accepted :
    OracleCheck.flight request.tx = 0 ∧
    OracleCheck.claim request.tx (some previous.row) 753315210 (some 200) (fun d => 140 + 10*d) = 0 ∧
    OracleApply.apply request.tx (some previous.row) flags = ⟨0,some updated.row,0⟩ := by
  refine ⟨by decide,by decide,?_⟩
  simp only [OracleApply.apply,OracleApply.adjustment,OracleApply.changed,resulting]
  rfl

end XRPL.OracleVectors
