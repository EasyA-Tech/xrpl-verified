import DelegateArray
import DelegateSet
import CredDomainRecord

/-! A complete Delegate ledger object with supplied transaction metadata. -/
namespace XRPL.DelegateRecord
open OracleWire (Bytes word readWord read_word)
open CredRecord (maybeWord readMaybe maybe_read maybe_bytes maybe_length)
open PaymentPacket (Reader bindR)
open NativeWire (putBE putBE_bytes)

structure Record where
  flags : Nat
  previousLedger : Nat
  previousID : Nat
  row : DelegateSet.Row
  deriving DecidableEq, Repr

def pair (a : DelegateSet.Row) : DelegateSet.Key := (a.account,a.authorize)

abbrev Valid (r : Record) :=
  r.flags < 256^4 ∧ r.previousLedger < 256^4 ∧ r.previousID < 256^32 ∧
  r.row.ownerPage < 256^8 ∧ r.row.destinationPage.getD 0 < 256^8 ∧
  r.row.account < 256^20 ∧ r.row.authorize < 256^20 ∧ r.row.sponsor.getD 0 < 256^20 ∧
  0 < r.row.permissions.length ∧ DelegateArray.Good r.row.permissions

def encode (r : Record) : Bytes :=
  word [0x11,0,0x83,0x22] 4 r.flags ++ word [0x25] 4 r.previousLedger ++
  word [0x34] 8 r.row.ownerPage ++ maybeWord [0x39] 8 r.row.destinationPage ++
  word [0x55] 32 r.previousID ++ word [0x81,20] 20 r.row.account ++
  word [0x85,20] 20 r.row.authorize ++ maybeWord [0x80,27,20] 20 r.row.sponsor ++
  DelegateArray.series r.row.permissions

def reader : Reader Record :=
  bindR (readWord [0x11,0,0x83,0x22] 4) fun fl =>
  bindR (readWord [0x25] 4) fun prev =>
  bindR (readWord [0x34] 8) fun page =>
  bindR (readMaybe [0x39] 8) fun destination =>
  bindR (readWord [0x55] 32) fun hash =>
  bindR (readWord [0x81,20] 20) fun account =>
  bindR (readWord [0x85,20] 20) fun authorize =>
  bindR (readMaybe [0x80,27,20] 20) fun sponsor =>
  bindR DelegateArray.readSeries fun perms tail =>
    some (⟨fl,prev,hash,⟨account,authorize,perms,page,destination,sponsor⟩⟩,tail)

theorem roundtrip {r : Record} (ok : Valid r) (t : Bytes) :
    reader (encode r ++ t) = some (r,t) := by
  obtain ⟨fl,seq,id,page,dest,acct,auth,sponsor,_,perms⟩ := ok
  have noSponsor : (DelegateArray.series r.row.permissions ++ t).take [0x80,27,20].length ≠
      [0x80,27,20] := by
    intro bad
    have eq := congrArg List.head? bad
    change some 0xf0 = some 0x80 at eq
    contradiction
  have noDest : ∀ xs, (word [0x55] 32 r.previousID ++ xs).take [0x39].length ≠ [0x39] := by
    intro xs
    change [0x55] ≠ [0x39]
    decide
  simp only [reader,encode,List.append_assoc,bindR,read_word fl,read_word seq,
    read_word page,maybe_read dest _ (noDest _),read_word id,read_word acct,read_word auth,
    maybe_read sponsor _ noSponsor,DelegateArray.series_ok perms]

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
    Codec.field 1 1 ++ putBE 2 131 ++ Codec.field 2 2 = [0x11,0,0x83,0x22] ∧
    Codec.field 2 5 = [0x25] ∧ Codec.field 3 4 = [0x34] ∧ Codec.field 3 9 = [0x39] ∧
    Codec.field 5 5 = [0x55] ∧ Codec.field 8 1 ++ Codec.vl 20 = [0x81,20] ∧
    Codec.field 8 5 ++ Codec.vl 20 = [0x85,20] ∧
    Codec.field 8 27 ++ Codec.vl 20 = [0x80,27,20] := by decide

theorem encode_bytes {r : Record} : ∀ b ∈ encode r, b < 256 := by
  simp only [encode,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,
    maybe_bytes (by decide) _ _,by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,
    by decide,putBE_bytes _ _,maybe_bytes (by decide) _ _,DelegateArray.series_bytes _⟩

theorem size (r : Record) :
    (encode r).length = 102 + 8*r.row.permissions.length +
      (if r.row.destinationPage.isSome then 9 else 0) +
      (if r.row.sponsor.isSome then 23 else 0) := by
  simp only [encode,word,List.length_append,NativeWire.putBE_length,maybe_length,
    DelegateArray.series_length,List.length_cons,List.length_nil]
  split <;> split <;> omega

theorem bounds {r : Record} (ok : Valid r) :
    110 ≤ (encode r).length ∧ (encode r).length ≤ 214 := by
  obtain ⟨_,_,_,_,_,_,_,_,low,high,_⟩ := ok
  rw [size]
  split <;> split <;> omega

theorem disjoint (r : Record) (s : CredRecord.Record) (d : CredDomainRecord.Record)
    (t u : Bytes) : encode r ++ t ≠ CredRecord.encode s ++ u ∧
      encode r ++ t ≠ CredDomainRecord.encode d ++ u := by
  constructor <;> intro eq <;> have h := congrArg (List.take 3) eq
  · change [0x11,0,0x83] = [0x11,0,0x81] at h
    contradiction
  · change [0x11,0,0x83] = [0x11,0,0x82] at h
    contradiction


end XRPL.DelegateRecord
