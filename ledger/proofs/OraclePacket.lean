import OracleRecord

/-! Canonical transaction subset with a sequence, native fee, one public key
    and one TxnSignature. No optional common transaction fields. -/
namespace XRPL.OraclePacket

open OracleWire
open OracleRecord (Fits metadata readMeta uri readURI read_meta read_uri vl_allowed anyBytes)
open PaymentPacket (Reader bindR blob readBlob keyOK sigOK blob_roundtrip)
open NativeWire (amountField readAmountField accountField readAccountField
  amountField_roundtrip accountField_roundtrip)

structure Auth where
  seq : Nat
  fee : Int
  key : Bytes
  sig : Bytes
  deriving DecidableEq, Repr

structure Set where
  auth : Auth
  tx : OracleCheck.Packet
  deriving DecidableEq, Repr

structure Delete where
  auth : Auth
  owner : Nat
  doc : Nat
  deriving DecidableEq, Repr

abbrev Accept (test : Bytes → Bool) (v : Bytes) :=
  OracleRecord.VL v ∧ test v = true

abbrev GoodAuth (a : Auth) :=
  a.seq < 256^4 ∧ 0 ≤ a.fee ∧ a.fee ≤ 100000000000000000 ∧
    Accept keyOK a.key ∧ Accept sigOK a.sig

abbrev Valid (p : Set) :=
  GoodAuth p.auth ∧ p.tx.time < 256^4 ∧ p.tx.doc < 256^4 ∧
  Fits p.tx.uri ∧ Fits p.tx.assetClass ∧ Fits p.tx.provider ∧
  0 < p.tx.account ∧ p.tx.account < 2^160 ∧ Good p.tx.data

abbrev ValidDelete (p : Delete) :=
  GoodAuth p.auth ∧ p.doc < 256^4 ∧ 0 < p.owner ∧ p.owner < 2^160

def piece (tag : Nat) : Option Bytes → Bytes
  | none => []
  | some v => metadata tag v

def metaOpt (tag : Nat) : Reader (Option Bytes) :=
  fun bs => if bs.take 2 = [0x70,tag] then
    (readMeta tag bs).map (fun r => (some r.1,r.2)) else some (none,bs)

theorem meta_ok {v : Option Bytes} (h : Fits v) (tag : Nat) (t : Bytes)
    (later : t.take 2 ≠ [0x70,tag]) :
    metaOpt tag (piece tag v ++ t) = some (v,t) := by
  cases v with
  | none => simp [metaOpt,piece,later]
  | some v =>
    have ok : OracleRecord.VL v := h
    rw [piece,metaOpt,if_pos (by rfl),read_meta ok]
    rfl

def pieces (x : OracleCheck.Packet) : Bytes :=
  uri x.uri ++ piece 28 x.assetClass ++ piece 29 x.provider ++ accountField false x.account

def readPieces : Reader (Option Bytes × Option Bytes × Option Bytes × Nat) :=
  bindR readURI fun u =>
  bindR (metaOpt 28) fun c =>
  bindR (metaOpt 29) fun p =>
  bindR (readAccountField false) fun a tail => some ((u,c,p,a),tail)

theorem pieces_ok {x : OracleCheck.Packet} (u : Fits x.uri)
    (c : Fits x.assetClass) (p : Fits x.provider) (a : NativeWire.goodID x.account)
    (tail : Bytes) :
    readPieces (pieces x ++ tail) = some ((x.uri,x.assetClass,x.provider,x.account),tail) := by
  have last : (accountField false x.account ++ tail).take 2 ≠ [0x70,29] := by
    change [0x81,20] ≠ [0x70,29]
    decide
  have sec : (piece 29 x.provider ++ (accountField false x.account ++ tail)).take 2 ≠
      [0x70,28] := by
    cases x.provider
    · change [0x81,20] ≠ [0x70,28]; decide
    · change [0x70,29] ≠ [0x70,28]; decide
  have first : (piece 28 x.assetClass ++ (piece 29 x.provider ++
        (accountField false x.account ++ tail))).head? ≠ some 0x75 := by
    cases x.assetClass <;> cases x.provider
    · change some 0x81 ≠ some 0x75; decide
    all_goals change some 0x70 ≠ some 0x75; decide
  simp only [pieces,List.append_assoc,readPieces,bindR,read_uri u _ first,
    meta_ok c _ _ sec,meta_ok p _ _ last,accountField_roundtrip _ _ a]

def authBytes (a : Auth) (sig : Bytes) :=
  amountField true a.fee ++ blob 0x73 a.key ++ sig

def readAuth (seq : Nat) (slot : Reader Bytes) : Reader Auth :=
  bindR (readAmountField true) fun fee =>
  bindR (readBlob 0x73 keyOK) fun key =>
  bindR slot fun sig tail => some (⟨seq,fee,key,sig⟩,tail)

theorem auth_ok {a : Auth} (ok : GoodAuth a) (slot : Reader Bytes) (sig val : Bytes)
    (hit : ∀ t, slot (sig ++ t) = some (val,t)) (tail : Bytes) :
    readAuth a.seq slot (authBytes a sig ++ tail) = some ({a with sig := val},tail) := by
  obtain ⟨_,l,h,⟨⟨size,bytes⟩,yes⟩,_⟩ := ok
  have fee : NativeWire.legal true a.fee := ⟨l,h⟩
  have key : PaymentPacket.Allowed keyOK a.key := ⟨size,bytes,yes⟩
  simp only [readAuth,authBytes,bindR,List.append_assoc,amountField_roundtrip _ _ fee,
    blob_roundtrip _ _ _ key,hit]

def setBody (p : Set) (sig : Bytes) :=
  word [0x12,0,51,0x24] 4 p.auth.seq ++
  word [0x2f] 4 p.tx.time ++ word [0x20,51] 4 p.tx.doc ++
  authBytes p.auth sig ++ pieces p.tx ++ series p.tx.data

def deleteBody (p : Delete) (sig : Bytes) :=
  word [0x12,0,52,0x24] 4 p.auth.seq ++
  word [0x20,51] 4 p.doc ++ authBytes p.auth sig ++ accountField false p.owner

def encode (p : Set) := setBody p (blob 0x74 p.auth.sig)
def encodeDelete (p : Delete) := deleteBody p (blob 0x74 p.auth.sig)
def signing (p : Set) := [0x53,0x54,0x58,0] ++ setBody p []
def signingDelete (p : Delete) := [0x53,0x54,0x58,0] ++ deleteBody p []

def reader (slot : Reader Bytes) : Reader Set :=
  bindR (readWord [0x12,0,51,0x24] 4) fun n =>
  bindR (readWord [0x2f] 4) fun t =>
  bindR (readWord [0x20,51] 4) fun d =>
  bindR (readAuth n slot) fun a =>
  bindR readPieces fun (u,c,v,k) =>
  bindR readSeries fun xs tail => some (⟨a,⟨k,d,t,v,u,c,xs⟩⟩,tail)

def readerDelete (slot : Reader Bytes) : Reader Delete :=
  bindR (readWord [0x12,0,52,0x24] 4) fun n =>
  bindR (readWord [0x20,51] 4) fun d =>
  bindR (readAuth n slot) fun a =>
  bindR (readAccountField false) fun k tail => some (⟨a,k,d⟩,tail)

theorem set_ok {p : Set} (ok : Valid p) (slot : Reader Bytes) (sig val : Bytes)
    (hit : ∀ t, slot (sig ++ t) = some (val,t)) (tail : Bytes) :
    reader slot (setBody p sig ++ tail) = some (⟨{p.auth with sig := val},p.tx⟩,tail) := by
  obtain ⟨a,b,c,u,d,e,f,g,k⟩ := ok
  simp only [reader,setBody,List.append_assoc,bindR,read_word a.1,read_word b,
    read_word c,auth_ok a slot sig val hit,pieces_ok u d e ⟨f,g⟩,series_ok k]

theorem delete_ok {p : Delete} (ok : ValidDelete p) (slot : Reader Bytes) (sig val : Bytes)
    (hit : ∀ t, slot (sig ++ t) = some (val,t)) (tail : Bytes) :
    readerDelete slot (deleteBody p sig ++ tail) =
      some (⟨{p.auth with sig := val},p.owner,p.doc⟩,tail) := by
  obtain ⟨a,b,c,d⟩ := ok
  have own : NativeWire.goodID p.owner := ⟨c,d⟩
  simp only [readerDelete,deleteBody,List.append_assoc,bindR,read_word a.1,read_word b,
    auth_ok a slot sig val hit,accountField_roundtrip _ _ own]

def slot := readBlob 0x74 sigOK
def skip : Reader Bytes := fun tail => some ([],tail)

theorem slot_ok {a : Auth} (ok : GoodAuth a) (tail : Bytes) :
    slot (blob 0x74 a.sig ++ tail) = some (a.sig,tail) := by
  obtain ⟨_,_,_,_,⟨size,bytes⟩,yes⟩ := ok
  exact blob_roundtrip _ _ _ ⟨size,bytes,yes⟩ _

theorem roundtrip {p : Set} (ok : Valid p) (t : Bytes) :
    reader slot (encode p ++ t) = some (p,t) :=
  set_ok ok slot _ _ (slot_ok ok.1) _

theorem delete_roundtrip {p : Delete} (ok : ValidDelete p) (t : Bytes) :
    readerDelete slot (encodeDelete p ++ t) = some (p,t) :=
  delete_ok ok slot _ _ (slot_ok ok.1) _

def decode := complete (reader slot) encode Valid
def decodeDelete := complete (readerDelete slot) encodeDelete ValidDelete

theorem decode_iff {p : Set} {bs : Bytes} :
    decode bs = some p ↔ Valid p ∧ bs = encode p := complete_iff roundtrip _ _

theorem decode_delete_iff {p : Delete} {bs : Bytes} :
    decodeDelete bs = some p ↔ ValidDelete p ∧ bs = encodeDelete p :=
  complete_iff delete_roundtrip _ _

theorem injective {p q : Set} (hp : Valid p) (hq : Valid q) (same : encode p = encode q) :
    p = q := by
  have eq := roundtrip hp []
  rw [same,roundtrip hq] at eq
  exact (Prod.mk.inj (Option.some.inj eq.symm)).1

theorem delete_injective {p q : Delete} (hp : ValidDelete p) (hq : ValidDelete q)
    (same : encodeDelete p = encodeDelete q) : p = q := by
  have eq := delete_roundtrip hp []
  rw [same,delete_roundtrip hq] at eq
  exact (Prod.mk.inj (Option.some.inj eq.symm)).1

def blank (p : Set) : Set := ⟨{p.auth with sig := []},p.tx⟩
def blankDelete (p : Delete) : Delete := ⟨{p.auth with sig := []},p.owner,p.doc⟩

theorem signing_iff {p q : Set} (hp : Valid p) (hq : Valid q) :
    signing p = signing q ↔ blank p = blank q := by
  constructor
  · intro same
    have same' := List.append_cancel_left same
    have hit := set_ok hp skip [] [] (fun _ => rfl) []
    rw [same',set_ok hq skip [] [] (fun _ => rfl)] at hit
    exact (Prod.mk.inj (Option.some.inj hit.symm)).1
  · intro h
    change signing (blank p) = signing (blank q)
    rw [h]

theorem signing_delete_iff {p q : Delete} (hp : ValidDelete p) (hq : ValidDelete q) :
    signingDelete p = signingDelete q ↔ blankDelete p = blankDelete q := by
  constructor
  · intro same
    have same' := List.append_cancel_left same
    have hit := delete_ok hp skip [] [] (fun _ => rfl) []
    rw [same',delete_ok hq skip [] [] (fun _ => rfl)] at hit
    exact (Prod.mk.inj (Option.some.inj hit.symm)).1
  · intro h
    change signingDelete (blankDelete p) = signingDelete (blankDelete q)
    rw [h]

theorem separate (p : Set) (q : Delete) : encode p ≠ encodeDelete q := by
  intro e
  have g := congrArg (fun xs : Bytes => xs[2]?) e
  change some 51 = some 52 at g
  contradiction

theorem headers :
    Codec.field 1 2 = [0x12] ∧ Codec.field 2 4 = [0x24] ∧ Codec.field 2 15 = [0x2f] ∧
    Codec.field 2 51 = [0x20,51] ∧ Codec.field 7 3 = [0x73] ∧
    Codec.field 7 4 = [0x74] ∧ Codec.field 7 5 = [0x75] ∧
    Codec.field 7 28 = [0x70,28] ∧ Codec.field 7 29 = [0x70,29] := by decide


theorem meta_bytes {n : Nat} {v : Option Bytes} (h : n < 256) (ok : Fits v) :
    ∀ b ∈ piece n v, b < 256 := by
  cases v with
  | none => simp [piece]
  | some v => exact OracleRecord.meta_bytes h ok

theorem field_bytes {a : Auth} (v : GoodAuth a) :
    (∀ b ∈ blob 0x73 a.key, b < 256) ∧ (∀ b ∈ blob 0x74 a.sig, b < 256) := by
  obtain ⟨_,_,_,⟨⟨k,kb⟩,kv⟩,⟨s,sb⟩,sv⟩ := v
  exact ⟨PaymentPacket.blob_bytes _ (by decide) (accept := keyOK) ⟨k,kb,kv⟩,
    PaymentPacket.blob_bytes _ (by decide) (accept := sigOK) ⟨s,sb,sv⟩⟩

theorem body_bytes {p : Set} (v : Valid p) {s : Bytes} (hs : ∀ b ∈ s, b < 256) :
    ∀ b ∈ setBody p s, b < 256 := by
  obtain ⟨a,_,_,u,c,b,_,_,_⟩ := v
  have f := NativeWire.field_sizes true false p.auth.fee p.tx.account
  simp only [setBody,word,authBytes,pieces,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,NativeWire.putBE_bytes _ _,by decide,NativeWire.putBE_bytes _ _,
    by decide,NativeWire.putBE_bytes _ _,f.2.2.1,(field_bytes a).1,hs,
    OracleRecord.uri_bytes u,meta_bytes (by decide) c,meta_bytes (by decide) b,
    f.2.2.2,series_bytes _⟩

theorem delete_body_bytes {p : Delete} (v : ValidDelete p) {s : Bytes}
    (hs : ∀ b ∈ s, b < 256) : ∀ b ∈ deleteBody p s, b < 256 := by
  have f := NativeWire.field_sizes true false p.auth.fee p.owner
  simp only [deleteBody,word,authBytes,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,NativeWire.putBE_bytes _ _,by decide,NativeWire.putBE_bytes _ _,
    f.2.2.1,(field_bytes v.1).1,hs,f.2.2.2⟩

theorem encode_bytes {p : Set} (v : Valid p) : ∀ b ∈ encode p, b < 256 :=
  body_bytes v (field_bytes v.1).2

theorem encode_delete_bytes {p : Delete} (v : ValidDelete p) :
    ∀ b ∈ encodeDelete p, b < 256 := delete_body_bytes v (field_bytes v.1).2

theorem signing_bytes {p : Set} (v : Valid p) : ∀ b ∈ signing p, b < 256 := by
  rw [signing,List.forall_mem_append]
  exact ⟨by decide,body_bytes v (by simp)⟩

theorem signing_delete_bytes {p : Delete} (v : ValidDelete p) :
    ∀ b ∈ signingDelete p, b < 256 := by
  rw [signingDelete,List.forall_mem_append]
  exact ⟨by decide,delete_body_bytes v (by simp)⟩

end XRPL.OraclePacket
