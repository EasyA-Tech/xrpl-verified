import CredArray

/-! Complete canonical PermissionedDomain records with owner metadata. -/
namespace XRPL.CredDomainRecord
open OracleWire (Bytes word readWord read_word)
open PaymentPacket (Reader bindR)
open CredRecord (maybeWord readMaybe maybe_read maybe_bytes maybe_length)
open NativeWire (putBE putBE_bytes)

structure Record where
  flags : Nat
  previousLedger : Nat
  previousID : Nat
  row : CredDomain.Row
  deriving DecidableEq, Repr

abbrev Valid (r : Record) :=
  r.flags < 256^4 ∧ r.row.sequence < 256^4 ∧ r.previousLedger < 256^4 ∧
  r.row.page < 256^8 ∧ r.previousID < 256^32 ∧ r.row.owner < 256^20 ∧
  r.row.sponsor.getD 0 < 256^20 ∧ 0 < r.row.accepted.length ∧ CredArray.Good r.row.accepted

def encode (r : Record) : Bytes :=
  word [0x11,0,0x82,0x22] 4 r.flags ++
  word [0x24] 4 r.row.sequence ++ word [0x25] 4 r.previousLedger ++
  word [0x34] 8 r.row.page ++ word [0x55] 32 r.previousID ++
  word [0x82,20] 20 r.row.owner ++
  maybeWord [0x80,27,20] 20 r.row.sponsor ++
  CredArray.series r.row.accepted

def reader : Reader Record :=
  bindR (readWord [0x11,0,0x82,0x22] 4) fun flags =>
  bindR (readWord [0x24] 4) fun sequence =>
  bindR (readWord [0x25] 4) fun prev =>
  bindR (readWord [0x34] 8) fun page =>
  bindR (readWord [0x55] 32) fun hash =>
  bindR (readWord [0x82,20] 20) fun owner =>
  bindR (readMaybe [0x80,27,20] 20) fun sponsor =>
  bindR CredArray.readSeries fun accepted tail =>
    some (⟨flags,prev,hash,⟨owner,sequence,accepted,page,sponsor⟩⟩,tail)

theorem roundtrip {r : Record} (ok : Valid r) (t : Bytes) :
    reader (encode r ++ t) = some (r,t) := by
  obtain ⟨a,b,c,d,e,f,g,_,i⟩ := ok
  have later : (CredArray.series r.row.accepted ++ t).take [0x80,27,20].length ≠
      [0x80,27,20] := by
    intro bad
    have eq := congrArg List.head? bad
    change some 0xf0 = some 0x80 at eq
    contradiction
  simp only [reader,encode,List.append_assoc,bindR,read_word a,read_word b,read_word c,
    read_word d,read_word e,read_word f,maybe_read g _ later,CredArray.series_ok i]

def decode := OracleWire.complete reader encode Valid

theorem decode_iff {bs : Bytes} {r : Record} :
    decode bs = some r ↔ Valid r ∧ bs = encode r :=
  OracleWire.complete_iff roundtrip bs r

theorem decode_encode {r : Record} (v : Valid r) : decode (encode r) = some r :=
  decode_iff.mpr ⟨v,rfl⟩

theorem prefix_unique {r s : Record} {t u : Bytes} (hr : Valid r) (hs : Valid s)
    (same : encode r ++ t = encode s ++ u) : r = s ∧ t = u := by
  have h := roundtrip hr t
  rw [same,roundtrip hs] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem injective {r s : Record} (hr : Valid r) (hs : Valid s) (same : encode r = encode s) :
    r = s := (prefix_unique hr hs (congrArg (· ++ []) same)).1

theorem release_headers :
    Codec.field 1 1 ++ putBE 2 130 ++ Codec.field 2 2 = [0x11,0,0x82,0x22] ∧
    Codec.field 2 4 = [0x24] ∧ Codec.field 2 5 = [0x25] ∧
    Codec.field 3 4 = [0x34] ∧ Codec.field 5 5 = [0x55] ∧
    Codec.field 8 2 ++ Codec.vl 20 = [0x82,20] ∧
    Codec.field 8 27 ++ Codec.vl 20 = [0x80,27,20] := by decide

theorem encode_bytes {r : Record} (ok : Valid r) : ∀ b ∈ encode r, b < 256 := by
  obtain ⟨_,_,_,_,_,_,_,_,i⟩ := ok
  simp only [encode,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,
    by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,
    maybe_bytes (by decide) _ _,CredArray.series_bytes i⟩

theorem bounds {r : Record} (ok : Valid r) :
    114 ≤ (encode r).length ∧ (encode r).length ≤ 1028 := by
  obtain ⟨_,_,_,_,_,_,_,n,i⟩ := ok
  have := CredArray.series_bounds i
  have sponsor : (maybeWord [0x80,27,20] 20 r.row.sponsor).length ≤ 23 := by
    rw [maybe_length]; split <;> decide
  simp only [encode,word,List.length_append,NativeWire.putBE_length,
    List.length_cons,List.length_nil]
  omega

theorem disjoint (r : Record) (s : CredRecord.Record) (t u : Bytes) :
    encode r ++ t ≠ CredRecord.encode s ++ u := by
  intro eq
  have h := congrArg (List.take 3) eq
  change [0x11,0,0x82] = [0x11,0,0x81] at h
  contradiction

end XRPL.CredDomainRecord
