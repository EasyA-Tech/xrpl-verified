import OracleWire

/-! Canonical encoding for an Oracle ledger row without LedgerIndex or Sponsor.
    Previous transaction metadata and flags are additional inputs. -/
namespace XRPL.OracleRecord

open OracleWire
open PaymentPacket (Reader bindR blob readBlob)
open OracleCheck (Row)
open NativeWire (putBE getBE_roundtrip)

structure Record where
  flags : Nat
  previousLedger : Nat
  previousID : Nat
  row : Row
  deriving DecidableEq, Repr

def anyBytes (_ : Bytes) := true
abbrev VL (bs : Bytes) := bs.length ≤ 918744 ∧ ∀ b ∈ bs, b < 256
abbrev Fits (v : Option Bytes) := VL (v.getD [])

theorem vl_allowed {bs : Bytes} (ok : VL bs) : PaymentPacket.Allowed anyBytes bs :=
  ⟨ok.1,ok.2,rfl⟩

def metadata (n : Nat) (bs : Bytes) := [0x70] ++ blob n bs
def readMeta (n : Nat) := expect [0x70] (readBlob n anyBytes)

theorem read_meta {n : Nat} {bs : Bytes} (ok : VL bs) (t : Bytes) :
    readMeta n (metadata n bs ++ t) = some (bs,t) := by
  rw [metadata,List.append_assoc,readMeta,expect_hit,
    PaymentPacket.blob_roundtrip _ _ _ (vl_allowed ok)]

def uri : Option Bytes → Bytes
  | some v => blob 0x75 v
  | none => []

def readURI := OracleWire.optional 0x75 (readBlob 0x75 anyBytes)

theorem read_uri {v : Option Bytes} (ok : Fits v) (t : Bytes)
    (later : t.head? ≠ some 0x75) :
    readURI (uri v ++ t) = some (v,t) := by
  cases v with
  | none => simp [readURI,OracleWire.optional,uri,later]
  | some v =>
    have ok' : VL v := ok
    rw [uri,readURI,OracleWire.optional,if_pos (by rfl),
      PaymentPacket.blob_roundtrip _ _ _ (vl_allowed ok')]
    rfl

def doc : Option Nat → Bytes
  | some v => word [0x20,51] 4 v
  | none => []
def readDoc := OracleWire.optional 0x20 (readWord [0x20,51] 4)

theorem read_doc {v : Option Nat} (ok : v.getD 0 < 256^4) (page : Nat) (t : Bytes) :
    readDoc (doc v ++ (word [0x34] 8 page ++ t)) =
      some (v,word [0x34] 8 page ++ t) := by
  cases v with
  | none => rfl
  | some v =>
    have h : v < 256^4 := ok
    rw [doc,readDoc,OracleWire.optional,if_pos (by rfl),read_word h]
    rfl

def encode (r : Record) : Bytes :=
  word [0x11,0,0x80,0x22] 4 r.flags ++
  word [0x25] 4 r.previousLedger ++
  word [0x2f] 4 r.row.time ++
  doc r.row.doc ++
  word [0x34] 8 r.row.page ++
  word [0x55] 32 r.previousID ++
  uri r.row.uri ++
  metadata 28 r.row.assetClass ++
  metadata 29 r.row.provider ++
  word [0x82,20] 20 r.row.owner ++
  series r.row.data

def reader : Reader Record :=
  bindR (readWord [0x11,0,0x80,0x22] 4) fun flags =>
  bindR (readWord [0x25] 4) fun prev =>
  bindR (readWord [0x2f] 4) fun time =>
  bindR readDoc fun id =>
  bindR (readWord [0x34] 8) fun page =>
  bindR (readWord [0x55] 32) fun hash =>
  bindR readURI fun address =>
  bindR (readMeta 28) fun asset =>
  bindR (readMeta 29) fun provider =>
  bindR (readWord [0x82,20] 20) fun owner =>
  bindR readSeries fun data tail =>
    some (⟨flags,prev,hash,⟨owner,id,time,provider,address,asset,data,page⟩⟩,tail)

abbrev Valid (r : Record) :=
  r.flags < 256^4 ∧ r.previousLedger < 256^4 ∧ r.row.time < 256^4 ∧
  r.row.doc.getD 0 < 256^4 ∧ r.row.page < 256^8 ∧ r.previousID < 256^32 ∧
  Fits r.row.uri ∧ VL r.row.assetClass ∧ VL r.row.provider ∧
  r.row.owner < 256^20 ∧ Good r.row.data

theorem roundtrip {r : Record} (ok : Valid r) (t : Bytes) :
    reader (encode r ++ t) = some (r,t) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := ok
  have later (tail : Bytes) : (metadata 28 r.row.assetClass ++ tail).head? ≠ some 0x75 := by
    change some 0x70 ≠ some 0x75
    decide
  have uri_ok (tail : Bytes) := read_uri g _ (later tail)
  simp only [reader,encode,List.append_assoc,bindR,read_word a,read_word b,read_word c,
    read_doc d,read_word e,read_word f,uri_ok,read_meta h,read_meta i,read_word j,series_ok k]

def decode := complete reader encode Valid

theorem decode_iff {bs : Bytes} {r : Record} :
    decode bs = some r ↔ Valid r ∧ bs = encode r :=
  complete_iff roundtrip _ _

theorem decode_encode {r : Record} (ok : Valid r) : decode (encode r) = some r :=
  decode_iff.mpr ⟨ok,rfl⟩

theorem unique {x y : Record} {s t : Bytes} (hx : Valid x) (hy : Valid y)
    (same : encode x ++ s = encode y ++ t) : x = y ∧ s = t := by
  have h := roundtrip hx s
  rw [same, roundtrip hy] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem injective {x y : Record} (hx : Valid x) (hy : Valid y)
    (same : encode x = encode y) : x = y :=
  (unique hx hy (congrArg (· ++ []) same)).1

theorem rejects_suffix {x : Record} (hx : Valid x) {t : Bytes} (ht : t ≠ []) :
    decode (encode x ++ t) = none := by
  cases h : decode (encode x ++ t) with
  | none => rfl
  | some y =>
    obtain ⟨hy,e⟩ := decode_iff.mp h
    exact (ht (unique hx hy (by rw [List.append_nil]; exact e)).2).elim

theorem release_fields (r : Record) :
    encode r =
      Codec.field 1 1 ++ putBE 2 128 ++ Codec.field 2 2 ++ putBE 4 r.flags ++
      Codec.field 2 5 ++ putBE 4 r.previousLedger ++
      Codec.field 2 15 ++ putBE 4 r.row.time ++
      (r.row.doc.map (fun d => Codec.field 2 51 ++ putBE 4 d)).getD [] ++
      Codec.field 3 4 ++ putBE 8 r.row.page ++
      Codec.field 5 5 ++ putBE 32 r.previousID ++
      (r.row.uri.map (fun u => Codec.field 7 5 ++ Codec.vl u.length ++ u)).getD [] ++
      Codec.field 7 28 ++ Codec.vl r.row.assetClass.length ++ r.row.assetClass ++
      Codec.field 7 29 ++ Codec.vl r.row.provider.length ++ r.row.provider ++
      Codec.field 8 2 ++ NativeWire.account (some r.row.owner) ++
      Codec.field 15 24 ++ content r.row.data := by
  cases hd : r.row.doc <;> cases hu : r.row.uri <;>
    simp only [encode,hd,hu,word,doc,uri,metadata,blob,series,List.append_assoc,
      List.cons_append,NativeWire.account,Option.map,Option.getD] <;> rfl

theorem uri_bytes {v : Option Bytes} (ok : Fits v) : ∀ b ∈ uri v, b < 256 := by
  cases v with
  | none => simp [uri]
  | some v => exact PaymentPacket.blob_bytes 0x75 (by decide) (vl_allowed ok)

theorem meta_bytes {n : Nat} (h : n < 256) {v : Bytes} (ok : VL v) :
    ∀ b ∈ metadata n v, b < 256 := by
  rw [metadata,List.forall_mem_append]
  exact ⟨by decide, PaymentPacket.blob_bytes n h (vl_allowed ok)⟩

theorem doc_bytes (v : Option Nat) : ∀ b ∈ doc v, b < 256 := by
  cases v with
  | none => simp [doc]
  | some v =>
    rw [doc,word,List.forall_mem_append]
    exact ⟨by decide,NativeWire.putBE_bytes _ _⟩

theorem encode_bytes {r : Record} (h : Valid r) : ∀ b ∈ encode r, b < 256 := by
  obtain ⟨_,_,_,_,_,_,u,c,p,_,_⟩ := h
  simp only [encode,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,NativeWire.putBE_bytes _ _,by decide,NativeWire.putBE_bytes _ _,
    by decide,NativeWire.putBE_bytes _ _,doc_bytes _,by decide,NativeWire.putBE_bytes _ _,
    by decide,NativeWire.putBE_bytes _ _,uri_bytes u,meta_bytes (by decide) c,
    meta_bytes (by decide) p,by decide,NativeWire.putBE_bytes _ _,series_bytes _⟩

end XRPL.OracleRecord
