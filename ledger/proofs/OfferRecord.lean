import OfferAmount
import OfferAdditional
import OfferBookView
import CredRecord

/-! Complete positive Offer entries for the modeled order flags. The order's
    index and quality are derived from serialized fields. -/
namespace XRPL.OfferRecord
open OracleWire (Bytes word readWord read_word expect expect_hit)
open CredRecord (maybeWord readMaybe maybe_read maybe_bytes maybe_length)
open PaymentPacket (Reader bindR)
open NativeWire (putBE putBE_bytes)
open OfferState (Order)
open OfferBookView (flags)

structure Record where
  previousLedger : Nat
  previousID : Nat
  order : Order
  deriving DecidableEq, Repr

abbrev Sized (r : Record) :=
  r.previousLedger < 256^4 ∧ r.previousID < 256^32 ∧
  r.order.row.sequence < 256^4 ∧ r.order.expiration.getD 0 < 256^4 ∧
  OfferAdditional.Fits r.order.row.book ∧ r.order.row.ownerPage < 256^8 ∧
  r.order.row.domain.getD 0 < 256^32 ∧ r.order.row.account < 256^20 ∧
  r.order.row.sponsor.getD 0 < 256^20 ∧ OfferAdditional.Valid r.order.row.additional

abbrev Valid (r : Record) :=
  Sized r ∧ OfferAmount.Valid r.order.pays ∧ OfferAmount.Valid r.order.gets ∧
  r.order.row.index = OfferIndex.number (r.order.row.account,r.order.row.sequence) ∧
  r.order.quality = r.order.row.book.directory % 2^64

def value (o : Order) := (flags o.passive o.sell o.row.hybrid).toNat
def has (n k : Nat) : Bool := n &&& k != 0

theorem flags_fit (o : Order) : value o < 256^4 := BitVec.isLt _

theorem mask (o : Order) :
    has (value o) 0x10000 = o.passive ∧ has (value o) 0x20000 = o.sell ∧
    has (value o) 0x40000 = o.row.hybrid := by
  unfold value
  cases o.passive <;> cases o.sell <;> cases o.row.hybrid <;> decide

def amount (tag : Nat) (a : OfferCreate.Amount) := [tag] ++ OfferAmount.encode a
def readAmount (tag : Nat) := expect [tag] OfferAmount.reader

theorem amount_ok {a : OfferCreate.Amount} (ok : OfferAmount.Valid a) (tag : Nat) (t : Bytes) :
    readAmount tag (amount tag a ++ t) = some (a,t) := by
  rw [amount,readAmount,List.append_assoc,expect_hit,OfferAmount.roundtrip ok]

def encode (r : Record) : Bytes :=
  word [0x11,0,0x6f,0x22] 4 (value r.order) ++ word [0x24] 4 r.order.row.sequence ++
  word [0x25] 4 r.previousLedger ++ maybeWord [0x2a] 4 r.order.expiration ++
  word [0x33] 8 r.order.row.book.page ++ word [0x34] 8 r.order.row.ownerPage ++
  word [0x55] 32 r.previousID ++ word [0x50,16] 32 r.order.row.book.directory ++
  maybeWord [0x50,34] 32 r.order.row.domain ++
  amount 0x64 r.order.pays ++ amount 0x65 r.order.gets ++
  word [0x81,20] 20 r.order.row.account ++ maybeWord [0x80,27,20] 20 r.order.row.sponsor ++
  OfferAdditional.encode r.order.row.additional

def reader : Reader Record :=
  bindR (readWord [0x11,0,0x6f,0x22] 4) fun fl =>
  bindR (readWord [0x24] 4) fun seq =>
  bindR (readWord [0x25] 4) fun prev =>
  bindR (readMaybe [0x2a] 4) fun expiry =>
  bindR (readWord [0x33] 8) fun page =>
  bindR (readWord [0x34] 8) fun owner =>
  bindR (readWord [0x55] 32) fun hash =>
  bindR (readWord [0x50,16] 32) fun directory =>
  bindR (readMaybe [0x50,34] 32) fun domain =>
  bindR (readAmount 0x64) fun pays =>
  bindR (readAmount 0x65) fun gets =>
  bindR (readWord [0x81,20] 20) fun account =>
  bindR (readMaybe [0x80,27,20] 20) fun sponsor =>
  bindR OfferAdditional.reader fun books t =>
    let row : OfferCancel.Row :=
      ⟨OfferIndex.number (account,seq),account,seq,owner,⟨directory,page⟩,
        books,has fl 0x40000,domain,sponsor⟩
    some (⟨prev,hash,⟨row,pays,gets,directory % 2^64,expiry,has fl 0x10000,has fl 0x20000⟩⟩,t)

theorem roundtrip {r : Record} (ok : Valid r) : reader (encode r) = some (r,[]) := by
  obtain ⟨⟨ledger,id,seq,exp,book,owner,dom,acc,spon,extra⟩,pays,gets,idx,q⟩ := ok
  have expiryLater (t : Bytes) :
      (word [0x33] 8 r.order.row.book.page ++ t).take [0x2a].length ≠ [0x2a] := by
    change [0x33] ≠ [0x2a]
    decide
  have domainLater (t : Bytes) :
      (amount 0x64 r.order.pays ++ t).take [0x50,34].length ≠ [0x50,34] := by
    intro h
    have eq := congrArg List.head? h
    change some 0x64 = some 0x50 at eq
    contradiction
  have sponsorRead := maybe_read spon _ (OfferAdditional.sponsor_after r.order.row.additional)
  have expRead (t : Bytes) := maybe_read exp _ (expiryLater t)
  have domRead (t : Bytes) := maybe_read dom _ (domainLater t)
  obtain ⟨p,s,h⟩ := mask r.order
  simp only [reader,encode,List.append_assoc,bindR,read_word (flags_fit r.order),
    read_word seq,read_word ledger,expRead,read_word book.1,read_word owner,
    read_word id,read_word book.2,domRead,amount_ok pays,amount_ok gets,read_word acc,
    sponsorRead,OfferAdditional.roundtrip extra,p,s,h,← idx,← q]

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

theorem injective {a b : Record} (va : Valid a) (vb : Valid b) (same : encode a = encode b) :
    a = b := by
  have h := roundtrip va
  rw [same,roundtrip vb] at h
  exact (Prod.mk.inj (Option.some.inj h.symm)).1

theorem headers :
    Codec.field 1 1 ++ putBE 2 111 ++ Codec.field 2 2 = [0x11,0,0x6f,0x22] ∧
    Codec.field 2 4 = [0x24] ∧ Codec.field 2 5 = [0x25] ∧ Codec.field 2 10 = [0x2a] ∧
    Codec.field 3 3 = [0x33] ∧ Codec.field 3 4 = [0x34] ∧ Codec.field 5 5 = [0x55] ∧
    Codec.field 5 16 = [0x50,16] ∧ Codec.field 5 34 = [0x50,34] ∧
    Codec.field 6 4 = [0x64] ∧ Codec.field 6 5 = [0x65] ∧
    Codec.field 8 1 ++ Codec.vl 20 = [0x81,20] ∧
    Codec.field 8 27 ++ Codec.vl 20 = [0x80,27,20] := by decide

theorem bytes (r : Record) : ∀ b ∈ encode r, b < 256 := by
  simp only [encode,word,amount,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,
    maybe_bytes (by decide) _ _,by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,
    by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,maybe_bytes (by decide) _ _,
    by decide,OfferAmount.bytes _,by decide,OfferAmount.bytes _,by decide,putBE_bytes _ _,
    maybe_bytes (by decide) _ _,OfferAdditional.bytes _⟩

theorem size (r : Record) :
    (encode r).length = 127 + (OfferAmount.encode r.order.pays).length +
      (OfferAmount.encode r.order.gets).length + (if r.order.expiration.isSome then 5 else 0) +
      (if r.order.row.domain.isSome then 34 else 0) +
      (if r.order.row.sponsor.isSome then 23 else 0) +
      (OfferAdditional.encode r.order.row.additional).length := by
  simp only [encode,word,amount,List.length_append,NativeWire.putBE_length,maybe_length,
    List.length_cons,List.length_nil]
  split <;> split <;> split <;> omega

theorem sized_bounds (r : Record) (h : (r.order.row.additional.getD []).length ≤ 1) :
    143 ≤ (encode r).length ∧ (encode r).length ≤ 333 := by
  have a := OfferAmount.bounds r.order.pays
  have b := OfferAmount.bounds r.order.gets
  rw [size,OfferAdditional.size]
  split <;> split <;> split <;> split <;> omega

theorem build_valid {r : Activation.Rules} {x : OfferCreate.Packet} {seq : Nat}
    {f : OfferDecision.Facts} {n id : Nat}
    (hn : n < 256^4) (hi : id < 256^32) (hs : seq < 256^4)
    (e : x.expiration.getD 0 < 256^4) (a : x.account < 256^20) (d : x.domain.getD 0 < 256^32)
    (po : f.ownerPage.getD 0 < 256^8) (pb : f.primaryPage.getD 0 < 256^8)
    (ps : OfferBuild.hybrid x = true → f.openPage.getD 0 < 256^8)
    (p : OfferAmount.Valid f.flow.pays) (g : OfferAmount.Valid f.flow.gets)
    (q : (OfferDecision.initial r x f).quality < 2^64) :
    Valid ⟨n,id,OfferBuild.build r x seq f⟩ := by
  refine ⟨⟨hn,hi,hs,e,⟨pb,?_⟩,po,d,a,by change 0 < 256^20; decide,?_⟩,p,g,rfl,(OfferBuild.rate q).symm⟩
  · exact OfferBookKey.bounded x.pays.asset x.gets.asset x.domain
      (OfferDecision.initial r x f).quality
  · change ∀ b ∈ (OfferBuild.row r x seq f).additional.getD [], OfferAdditional.Fits b
    by_cases h : OfferBuild.hybrid x = true
    · simp only [OfferBuild.row,h,if_true,Option.getD_some,List.mem_singleton]
      rintro b rfl
      exact ⟨ps h,OfferBookKey.bounded x.pays.asset x.gets.asset none
        (OfferBookKey.openRate r (OfferDecision.initial r x f).quality f.residualRate)⟩
    simp [OfferBuild.row,h]

theorem references {bs : Bytes} {r : Record} (h : decode bs = some r) :
    r.order.row.index = OfferIndex.number (r.order.row.account,r.order.row.sequence) ∧
    r.order.row.index < 2^256 ∧ r.order.quality = r.order.row.book.directory % 2^64 ∧
    r.order.quality < 2^64 ∧
    ∀ p ∈ OfferCancel.refs r.order.row, OfferIndex.address p < 2^256 := by
  obtain ⟨⟨s,_,_,i,q⟩,_⟩ := decode_iff.mp h
  refine ⟨i,i.symm ▸ OfferIndex.width _,q,q.symm ▸ Nat.mod_lt _ (by decide),?_⟩
  intro p hp
  simp only [OfferCancel.refs,List.mem_cons,List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨b,hb,rfl⟩
  · exact OfferIndex.page_width _ _ (CredDomainKeys.bounded _)
  · exact OfferIndex.page_width _ _ s.2.2.2.2.1.2
  · exact OfferIndex.page_width _ _ (s.2.2.2.2.2.2.2.2.2 b hb).2

end XRPL.OfferRecord
