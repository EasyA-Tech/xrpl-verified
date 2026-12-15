import CredActions
import OracleRecord

/-! Canonical Credential entry with an optional sponsor. The terminal
    Sponsor field means that this profile needs the outer record boundary. -/
namespace XRPL.CredRecord

open OracleWire (Bytes word readWord read_word)
open OracleRecord (metadata uri readURI readMeta read_meta read_uri)
open PaymentPacket (Reader bindR)
open NativeWire (putBE putBE_bytes)

structure Record where
  previousLedger : Nat
  previousID : Nat
  row : CredActions.Row
  deriving DecidableEq, Repr

def maybeWord (tag : Bytes) (width : Nat) : Option Nat → Bytes
  | none => []
  | some n => word tag width n

def readMaybe (tag : Bytes) (width : Nat) : Reader (Option Nat) := fun bs =>
  if bs.take tag.length = tag then (readWord tag width bs).map fun p => (some p.1,p.2)
  else some (none,bs)

theorem maybe_read {tag : Bytes} {n : Nat} {v : Option Nat}
    (ok : v.getD 0 < 256^n) (t : Bytes) (later : t.take tag.length ≠ tag) :
    readMaybe tag n (maybeWord tag n v ++ t) = some (v,t) := by
  cases v with
  | none => simp [maybeWord,readMaybe,later]
  | some v =>
    have bound : v < 256^n := ok
    have head : (word tag n v ++ t).take tag.length = tag := by
      simp [word,List.append_assoc]
    rw [maybeWord,readMaybe,if_pos head,read_word bound]
    rfl

theorem maybe_bytes {tag : Bytes} (h : ∀ b ∈ tag, b < 256) (n : Nat) (v : Option Nat) :
    ∀ b ∈ maybeWord tag n v, b < 256 := by
  cases v with
  | none => simp [maybeWord]
  | some v =>
    rw [maybeWord,word,List.forall_mem_append]
    exact ⟨h,putBE_bytes _ _⟩

theorem maybe_length (tag : Bytes) (n : Nat) (v : Option Nat) :
    (maybeWord tag n v).length = if v.isSome then tag.length + n else 0 := by
  cases v <;> simp [maybeWord,word]

def flags (accepted : Bool) : Nat := if accepted then 0x10000 else 0

theorem flags_fit (a : Bool) : flags a < 256^4 := by cases a <;> decide

theorem flag_ok (a : Bool) : (flags a == 0x10000) = a := by cases a <;> rfl

abbrev TypeOK (v : Bytes) :=
  0 < v.length ∧ v.length ≤ 64 ∧ ∀ b ∈ v, b < 256

abbrev UriOK (v : Option Bytes) :=
  0 < (v.getD [0]).length ∧ (v.getD []).length ≤ 256 ∧ ∀ b ∈ v.getD [], b < 256

theorem type_vl {v : Bytes} (h : TypeOK v) : OracleRecord.VL v :=
  ⟨Nat.le_trans h.2.1 (by decide),h.2.2⟩

theorem uri_vl {v : Option Bytes} (h : UriOK v) : OracleRecord.Fits v :=
  ⟨Nat.le_trans h.2.1 (by decide),h.2.2⟩

abbrev Valid (r : Record) :=
  r.previousLedger < 256^4 ∧ r.row.expiry.getD 0 < 256^4 ∧
  r.row.issuerPage < 256^8 ∧ r.row.subjectPage.getD 0 < 256^8 ∧
  r.previousID < 256^32 ∧ UriOK r.row.uri ∧ TypeOK r.row.kind ∧
  r.row.issuer < 256^20 ∧ r.row.subject < 256^20 ∧ r.row.sponsor.getD 0 < 256^20

def encode (r : Record) : Bytes :=
  word [0x11,0,0x81,0x22] 4 (flags r.row.accepted) ++
  word [0x25] 4 r.previousLedger ++
  maybeWord [0x2a] 4 r.row.expiry ++
  word [0x30,27] 8 r.row.issuerPage ++
  maybeWord [0x30,28] 8 r.row.subjectPage ++
  word [0x55] 32 r.previousID ++
  uri r.row.uri ++ metadata 31 r.row.kind ++
  word [0x84,20] 20 r.row.issuer ++
  word [0x80,24,20] 20 r.row.subject ++
  maybeWord [0x80,27,20] 20 r.row.sponsor

def reader : Reader Record :=
  bindR (readWord [0x11,0,0x81,0x22] 4) fun fl =>
  bindR (readWord [0x25] 4) fun prev =>
  bindR (readMaybe [0x2a] 4) fun expiry =>
  bindR (readWord [0x30,27] 8) fun issuerPage =>
  bindR (readMaybe [0x30,28] 8) fun subjectPage =>
  bindR (readWord [0x55] 32) fun hash =>
  bindR readURI fun address =>
  bindR (readMeta 31) fun kind =>
  bindR (readWord [0x84,20] 20) fun issuer =>
  bindR (readWord [0x80,24,20] 20) fun subject =>
  bindR (readMaybe [0x80,27,20] 20) fun sponsor tail =>
    some (⟨prev,hash,⟨subject,issuer,kind,address,expiry,fl == 0x10000,
      issuerPage,subjectPage,sponsor⟩⟩,tail)

theorem roundtrip {r : Record} (ok : Valid r) : reader (encode r) = some (r,[]) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := ok
  have expiryLater (t : Bytes) :
      (word [0x30,27] 8 r.row.issuerPage ++ t).take [0x2a].length ≠ [0x2a] := by
    change [0x30] ≠ [0x2a]
    decide
  have subjectLater (t : Bytes) :
      (word [0x55] 32 r.previousID ++ t).take [0x30,28].length ≠ [0x30,28] := by
    intro bad
    have eq := congrArg List.head? bad
    change some 0x55 = some 0x30 at eq
    contradiction
  have uriLater (t : Bytes) : (metadata 31 r.row.kind ++ t).head? ≠ some 0x75 := by
    change some 0x70 ≠ some 0x75
    decide
  have expiryRead (t : Bytes) := maybe_read b _ (expiryLater t)
  have subjectRead (t : Bytes) := maybe_read d _ (subjectLater t)
  have uriRead (t : Bytes) := read_uri (uri_vl f) _ (uriLater t)
  have sponsorRead := maybe_read (tag := [0x80,27,20]) j [] (by decide)
  rw [List.append_nil] at sponsorRead
  simp only [reader,encode,List.append_assoc,bindR,read_word (flags_fit _),read_word a,
    expiryRead,read_word c,subjectRead,read_word e,uriRead,read_meta (type_vl g),
    read_word h,read_word i,sponsorRead,flag_ok]

def decode := OracleWire.complete reader encode Valid

theorem decode_iff {bs : Bytes} {r : Record} :
    decode bs = some r ↔ Valid r ∧ bs = encode r := by
  constructor
  · intro h
    unfold decode OracleWire.complete at h
    split at h
    · split at h
      · rename_i ok
        obtain rfl := Option.some.inj h
        exact ok
      · contradiction
    · contradiction
  · rintro ⟨ok,rfl⟩
    simp only [decode,OracleWire.complete,roundtrip ok]
    exact if_pos ⟨ok,trivial⟩

theorem decode_encode {r : Record} (v : Valid r) : decode (encode r) = some r :=
  decode_iff.mpr ⟨v,rfl⟩

theorem injective {r s : Record} (a : Valid r) (b : Valid s) (e : encode r = encode s) :
    r = s := by
  have h := decode_encode a
  rw [e,decode_encode b] at h
  exact Option.some.inj h.symm

theorem release_headers :
    Codec.field 1 1 ++ putBE 2 129 ++ Codec.field 2 2 = [0x11,0,0x81,0x22] ∧
    Codec.field 2 5 = [0x25] ∧ Codec.field 2 10 = [0x2a] ∧
    Codec.field 3 27 = [0x30,27] ∧ Codec.field 3 28 = [0x30,28] ∧
    Codec.field 5 5 = [0x55] ∧ Codec.field 7 5 = [0x75] ∧ Codec.field 7 31 = [0x70,31] ∧
    Codec.field 8 4 ++ Codec.vl 20 = [0x84,20] ∧
    Codec.field 8 24 ++ Codec.vl 20 = [0x80,24,20] ∧
    Codec.field 8 27 ++ Codec.vl 20 = [0x80,27,20] := by decide

theorem encode_bytes {r : Record} (ok : Valid r) : ∀ b ∈ encode r, b < 256 := by
  obtain ⟨_,_,_,_,_,u,k,_,_,_⟩ := ok
  simp only [encode,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,maybe_bytes (by decide) _ _,
    by decide,putBE_bytes _ _,maybe_bytes (by decide) _ _,by decide,putBE_bytes _ _,
    OracleRecord.uri_bytes (uri_vl u),OracleRecord.meta_bytes (by decide) (type_vl k),
    by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,maybe_bytes (by decide) _ _⟩

theorem kind_size {v : Bytes} (h : TypeOK v) :
    (metadata 31 v).length = 3 + v.length := by
  have vl : Codec.vl v.length = [v.length] := by
    rw [Codec.vl,if_pos (Nat.le_trans h.2.1 (by decide))]
  simp [metadata,PaymentPacket.blob,vl]
  omega

theorem uri_size {v : Option Bytes} (h : UriOK v) : (uri v).length ≤ 259 := by
  cases v with
  | none => decide
  | some u =>
    have bound : u.length ≤ 256 := h.2.1
    have vl : (Codec.vl u.length).length ≤ 2 := by
      unfold Codec.vl
      split
      · simp
      · rw [if_pos (by omega)]
        simp
    simp only [uri,PaymentPacket.blob,List.length_cons,List.length_append]; omega

theorem bounds {r : Record} (ok : Valid r) :
    105 ≤ (encode r).length ∧ (encode r).length ≤ 465 := by
  obtain ⟨_,_,_,_,_,u,k,_,_,_⟩ := ok
  have := uri_size u
  have := k.1
  have := k.2.1
  have page : (maybeWord [0x30,28] 8 r.row.subjectPage).length ≤ 10 := by
    rw [maybe_length]; split <;> decide
  have expiry : (maybeWord [0x2a] 4 r.row.expiry).length ≤ 5 := by
    rw [maybe_length]; split <;> decide
  have sponsor : (maybeWord [0x80,27,20] 20 r.row.sponsor).length ≤ 23 := by
    rw [maybe_length]; split <;> decide
  simp only [encode,word,List.length_append,NativeWire.putBE_length,
    List.length_cons,List.length_nil,kind_size k]
  omega

def sponsored (r : Record) (s : Option Nat) : Record := {r with row := {r.row with sponsor := s}}

theorem sponsor_at_end (r : Record) (s : Nat) :
    encode (sponsored r (some s)) = encode (sponsored r none) ++
      (Codec.field 8 27 ++ NativeWire.account (some s)) := by
  simp only [sponsored,encode,maybeWord,List.append_nil]
  rfl

theorem sponsor_extends {r : Record} (ok : Valid r) {s : Nat} (fit : s < 256^20) :
    decode (encode (sponsored r none) ++ (Codec.field 8 27 ++ NativeWire.account (some s))) =
      some (sponsored r (some s)) := by
  rw [← sponsor_at_end]
  obtain ⟨a,b,c,d,e,f,g,h,i,_⟩ := ok
  exact decode_encode ⟨a,b,c,d,e,f,g,h,i,fit⟩

end XRPL.CredRecord
