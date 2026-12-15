import Footprint

/-! Required fields of an ordinary AccountRoot, without optional or default fields. -/
namespace XRPL.RootCodec
open SHAMap NativeWire

structure Row where
  address : Nat
  flags : Nat
  sequence : Nat
  owners : Nat
  balance : Int
  previousLedger : Nat
  previousID : Digest

structure Valid (r : Row) : Prop where
  address : 0 < r.address ∧ r.address < 2^160
  flags : r.flags < 2^32
  sequence : r.sequence < 2^32
  owners : r.owners < 2^32
  balance : 0 ≤ r.balance ∧ r.balance ≤ 100000000000000000
  previousLedger : r.previousLedger < 2^32

def project (r : Row) : AccountJournal.Account :=
  ⟨r.balance,r.sequence,r.flags / 65536 % 2 == 1⟩

def word (n x : Nat) : Footprint.Word n :=
  ⟨(TxMap.bytes (putBE n x)).toArray,by simp [TxMap.bytes]⟩

def digestWord (d : Digest) : Footprint.Word 32 :=
  ⟨(List.ofFn d).toArray,by simp⟩

def values (r : Row) : Footprint.Values :=
  ⟨word 4 r.flags,word 4 r.sequence,word 4 r.owners,
    word 8 (nativeWord r.balance),word 20 r.address⟩

local instance digestDecEq : DecidableEq Digest := fun d e =>
  decidable_of_iff (List.ofFn d = List.ofFn e)
    ⟨fun h => SHAMap.ofFn_unique h,fun h => congrArg List.ofFn h⟩

def prior (r : Row) : Option Footprint.Thread :=
  if r.previousID = zeroDigest then none else
    some ⟨word 4 r.previousLedger,digestWord r.previousID⟩

def encode (r : Row) : Blob :=
  [0x11,0,0x61,0x22] ++ (word 4 r.flags).toList ++
  [0x24] ++ (word 4 r.sequence).toList ++
  [0x25] ++ (word 4 r.previousLedger).toList ++
  [0x2d] ++ (word 4 r.owners).toList ++
  [0x55] ++ List.ofFn r.previousID ++
  [0x62] ++ (word 8 (nativeWord r.balance)).toList ++
  [0x81,20] ++ (word 20 r.address).toList

def readWord (n : Nat) (bs : Blob) : Nat :=
  ((getBE n (bs.map Fin.val)).map Prod.fst).getD 0

def candidate (bs : Blob) : Row :=
  ⟨readWord 20 (bs.drop 67),readWord 4 (bs.drop 4),readWord 4 (bs.drop 9),
    readWord 4 (bs.drop 19),(unpack (readWord 8 (bs.drop 57))).getD (-1),
    readWord 4 (bs.drop 14),fun i => bs[24+i.val]?.getD 0⟩

def bounds (r : Row) : Bool :=
  decide ((0 < r.address ∧ r.address < 2^160) ∧ r.flags < 2^32 ∧
    r.sequence < 2^32 ∧ r.owners < 2^32 ∧
    (0 ≤ r.balance ∧ r.balance ≤ 100000000000000000) ∧ r.previousLedger < 2^32)

/-- Read fixed-offset fields, then require an exact canonical reconstruction. -/
def decode (bs : Blob) : Option Row :=
  let r := candidate bs
  if bounds r && encode r == bs then some r else none

theorem length_encode (r : Row) : (encode r).length = 87 := by
  simp [encode]

theorem word_bytes (n x : Nat) :
    (word n x).toList = TxMap.bytes (putBE n x) := by
  change (TxMap.bytes _).toArray.toList = _
  rw [List.toList_toArray]

theorem digest_bytes (d : Digest) : (digestWord d).toList = List.ofFn d := by
  change (List.ofFn d).toArray.toList = _
  rw [List.toList_toArray]

theorem read_word (n x : Nat) (h : x < 256^n) (tail : Blob) :
    readWord n ((word n x).toList ++ tail) = x := by
  simp only [readWord,word_bytes,List.map_append,TxMap.bytes_exact (putBE_bytes _ _),
    getBE_roundtrip _ _ h,Option.map_some,Option.getD_some]
  rfl

theorem word_injective {n x y : Nat} (hx : x < 256^n) (hy : y < 256^n)
    (eq : word n x = word n y) : x = y := by
  have h := read_word _ _ hx []
  rw [eq,read_word _ _ hy] at h
  exact h.symm

theorem skip {i : Nat} {a b : Blob} (h : a.length ≤ i) :
    (a ++ b).drop i = b.drop (i - a.length) := by
  have law := List.drop_append (l₁ := a) (l₂ := b) (i - a.length)
  rwa [Nat.add_sub_of_le h] at law

theorem read_digest (r : Row) :
    (fun i : Fin 32 => (encode r)[24+i.val]?.getD 0) = r.previousID := by
  funext i
  rw [← List.getElem?_drop]
  simp (disch := simp) only [encode,List.append_assoc,skip,List.length_cons,List.length_nil,
    Vector.length_toList,List.length_ofFn,Nat.reduceSub,Nat.reduceAdd,List.drop_zero]
  rw [List.getElem?_append_left (by simp [i.isLt]),List.getElem?_ofFn,dif_pos i.isLt]
  rfl

theorem candidate_encode {r : Row} (h : Valid r) : candidate (encode r) = r := by
  have addr : r.address < 256^20 := h.address.2
  have flags : r.flags < 256^4 := h.flags
  have seq : r.sequence < 256^4 := h.sequence
  have owners : r.owners < 256^4 := h.owners
  have prev : r.previousLedger < 256^4 := h.previousLedger
  have legal : fitsXRP r.balance := legal_fits (fee := true) h.balance
  have amount := word_fits _ legal
  have parsed := (unpack_iff (nativeWord r.balance) r.balance).mpr ⟨legal,rfl⟩
  have address := read_word _ _ addr []
  rw [List.append_nil] at address
  unfold candidate
  rw [read_digest]
  simp (disch := simp) only [encode,List.append_assoc,skip,List.length_cons,List.length_nil,
    Vector.length_toList,List.length_ofFn,Nat.reduceSub,Nat.reduceAdd,List.drop_zero,
    address,read_word _ _ flags,read_word _ _ seq,read_word _ _ owners,
    read_word _ _ prev,read_word _ _ amount,parsed,Option.getD_some]

theorem bounds_iff (r : Row) : bounds r = true ↔ Valid r := by
  simp only [bounds,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.address,h.flags,h.sequence,h.owners,h.balance,h.previousLedger⟩⟩

theorem decode_encode {r : Row} (h : Valid r) : decode (encode r) = some r := by
  simp [decode,candidate_encode h,(bounds_iff _).mpr h]

theorem decode_iff {bs : SHAMap.Blob} {r : Row} :
    decode bs = some r ↔ Valid r ∧ bs = encode r := by
  refine ⟨?_,by rintro ⟨h,rfl⟩; exact decode_encode h⟩
  intro h
  simp only [decode] at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,bounds_iff] at ok
    obtain rfl := Option.some.inj h
    exact ⟨ok.1,ok.2.symm⟩
  · contradiction

theorem injective {a b : Row} (ha : Valid a) (hb : Valid b)
    (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  rwa [decode_encode ha,decode_encode hb,Option.some.injEq] at h

theorem prior_none_iff (r : Row) : prior r = none ↔ r.previousID = zeroDigest := by
  simp [prior]

theorem prior_some {r : Row} (h : r.previousID ≠ zeroDigest) :
    prior r = some ⟨word 4 r.previousLedger,digestWord r.previousID⟩ := by
  simp [prior,h]

/-- The exact required field stream in ascending field-code order. -/
theorem release_fields (r : Row) :
    (encode r).map Fin.val =
      Codec.field 1 1 ++ putBE 2 0x0061 ++
      Codec.field 2 2 ++ putBE 4 r.flags ++
      Codec.field 2 4 ++ putBE 4 r.sequence ++
      Codec.field 2 5 ++ putBE 4 r.previousLedger ++
      Codec.field 2 13 ++ putBE 4 r.owners ++
      Codec.field 5 5 ++ (List.ofFn r.previousID).map Fin.val ++
      Codec.field 6 2 ++ amount r.balance ++
      Codec.field 8 1 ++ account (some r.address) := by
  simp only [encode,word_bytes,List.map_append,TxMap.bytes_exact (putBE_bytes _ _),
    List.map_cons,List.map_nil,List.append_assoc]
  rfl

theorem wrong_length {bs : Blob} (bad : bs.length ≠ 87) : decode bs = none := by
  cases h : decode bs with
  | none => rfl
  | some r =>
    have shape := (decode_iff.mp h).2
    exact False.elim (bad (by rw [shape,length_encode]))

theorem password_bit (r : Row) :
    (project r).passwordSpent = true ↔ r.flags &&& 0x00010000 ≠ 0 := by
  have mask : r.flags &&& 0x00010000 = 0 ↔ r.flags / 65536 % 2 = 0 :=
    bit_mask r.flags 16
  rw [Ne,mask]
  simp only [project,beq_iff_eq]
  omega

theorem final_fields (r : Row) :
    (Footprint.fields (values r)).map Fin.val =
      Codec.field 2 2 ++ putBE 4 r.flags ++
      Codec.field 2 4 ++ putBE 4 r.sequence ++
      Codec.field 2 13 ++ putBE 4 r.owners ++
      Codec.field 6 2 ++ amount r.balance ++
      Codec.field 8 1 ++ account (some r.address) := by
  simp only [Footprint.fields,values,word_bytes,List.map_append,TxMap.bytes_exact (putBE_bytes _ _),
    List.map_cons,List.map_nil,List.append_assoc]
  rfl

theorem prior_fields (r : Row) :
    (Footprint.threading (prior r)).map Fin.val =
      if r.previousID = zeroDigest then [] else
      Codec.field 2 5 ++ putBE 4 r.previousLedger ++
      Codec.field 5 5 ++ (List.ofFn r.previousID).map Fin.val := by
  unfold prior
  split
  · rfl
  · simp only [Footprint.threading,word_bytes,digest_bytes,List.map_append,
      TxMap.bytes_exact (putBE_bytes _ _),List.map_cons,List.map_nil,List.append_assoc]
    rfl

theorem drops_iff {a b : Row} (ha : Valid a) (hb : Valid b) :
    (values a).drops = (values b).drops ↔ a.balance = b.balance := by
  have fa := legal_fits (fee := true) (x := a.balance) ha.balance
  have fb := legal_fits (fee := true) (x := b.balance) hb.balance
  constructor
  · intro eq
    have same := word_injective (word_fits _ fa) (word_fits _ fb) eq
    have da := (unpack_iff _ a.balance).mpr ⟨fa,rfl⟩
    exact Option.some.inj (da.symm.trans ((unpack_iff _ b.balance).mpr ⟨fb,same⟩))
  · intro eq
    simp [values,eq]

theorem values_iff {a b : Row} (ha : Valid a) (hb : Valid b) :
    values a = values b ↔
      a.flags = b.flags ∧ a.sequence = b.sequence ∧ a.owners = b.owners ∧
      a.balance = b.balance ∧ a.address = b.address := by
  constructor
  · intro eq
    have same := (drops_iff ha hb).mp (congrArg Footprint.Values.drops eq)
    simp only [values,Footprint.Values.mk.injEq] at eq
    obtain ⟨f,s,o,_,k⟩ := eq
    exact ⟨word_injective (n := 4) ha.flags hb.flags f,
           word_injective (n := 4) ha.sequence hb.sequence s,
           word_injective (n := 4) ha.owners hb.owners o, same,
           word_injective (n := 20) ha.address.2 hb.address.2 k⟩
  · rintro ⟨f,s,o,d,k⟩
    simp [values,f,s,o,d,k]

theorem digest_injective {a b : Digest} (eq : digestWord a = digestWord b) : a = b := by
  apply SHAMap.ofFn_unique
  rw [← digest_bytes,← digest_bytes,eq]

/-- A zero prior transaction ID suppresses both previous-transaction
    fields in the metadata, even when the stored ledger number is nonzero. -/
theorem prior_iff {a b : Row} (ha : Valid a) (hb : Valid b) :
    prior a = prior b ↔ a.previousID = b.previousID ∧
      (a.previousID ≠ zeroDigest → a.previousLedger = b.previousLedger) := by
  by_cases za : a.previousID = zeroDigest
  · rw [(prior_none_iff a).mpr za,eq_comm,prior_none_iff]
    simp [za,eq_comm]
  by_cases zb : b.previousID = zeroDigest
  · rw [(prior_none_iff b).mpr zb,prior_none_iff]
    simp [zb,za]
  rw [prior_some za,prior_some zb,Option.some.injEq,Footprint.Thread.mk.injEq]
  constructor
  · rintro ⟨ledger,tx⟩
    exact ⟨digest_injective tx,fun _ =>
      word_injective (n := 4) ha.previousLedger hb.previousLedger ledger⟩
  · rintro ⟨tx,ledger⟩
    rw [tx,ledger za]
    exact ⟨rfl,rfl⟩

theorem recover_row {a b : Row} (ha : Valid a) (hb : Valid b)
    (same : values a = values b) (thread : prior a = prior b)
    (zero : a.previousID = zeroDigest → a.previousLedger = b.previousLedger) : a = b := by
  obtain ⟨f,s,o,d,k⟩ := (values_iff ha hb).mp same
  obtain ⟨id,other⟩ := (prior_iff ha hb).mp thread
  have ledger := Classical.byCases zero other
  cases a
  cases b
  exact (Row.mk.injEq ..).mpr ⟨k,f,s,o,d,ledger,id⟩

/-- A boundary example with all four UInt32 fields at their maximum,
    the largest in-range balance and the largest 160-bit account ID. -/
def edge : Row :=
  ⟨2^160-1,2^32-1,2^32-1,2^32-1,100000000000000000,2^32-1,fun _ => 255⟩

theorem edge_accepted : decode (encode edge) = some edge := by
  apply decode_encode
  constructor <;> decide

#print axioms decode_iff
#print axioms injective
#print axioms release_fields
#print axioms password_bit
#print axioms final_fields
#print axioms prior_fields
#print axioms values_iff
#print axioms prior_iff
#print axioms recover_row
#print axioms edge_accepted

end XRPL.RootCodec
