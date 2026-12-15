import NativeWire

/-! Restricted, canonical direct XRP Payment transaction and signing preimage. -/
namespace XRPL.PaymentPacket
open XRPL.NativeWire

structure Packet where
  seq : Nat
  amount : Int
  fee : Int
  key : List Nat
  sig : List Nat
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr

def keyOK (xs : List Nat) : Bool :=
  xs.length == 33 && (xs.head? == some 2 || xs.head? == some 3 || xs.head? == some 0xed)

def sigOK (xs : List Nat) : Bool := !xs.isEmpty

structure Allowed (accept : List Nat → Bool) (xs : List Nat) : Prop where
  size : xs.length ≤ 918744
  bytes : ∀ b ∈ xs, b < 256
  ok : accept xs = true

def blob (tag : Nat) (xs : List Nat) : List Nat :=
  tag :: (Codec.vl xs.length ++ xs)

abbrev Reader (α : Type) := List Nat → Option (α × List Nat)

def readBlob (tag : Nat) (accept : List Nat → Bool) : Reader (List Nat)
  | [] => none
  | t :: bs => do
    if t ≠ tag then none else
    let (n, rest) ← Codec.readVL bs
    let xs := rest.take n
    if n ≤ rest.length ∧ (∀ b ∈ xs, b < 256) ∧ accept xs = true then
      some (xs,rest.drop n)
    else none

theorem blob_roundtrip (tag : Nat) (accept : List Nat → Bool)
    (xs : List Nat) (h : Allowed accept xs) (tail : List Nat) :
    readBlob tag accept (blob tag xs ++ tail) = some (xs,tail) := by
  simp [readBlob, blob, List.append_assoc, Codec.vl_roundtrip _ h.size, h.ok]
  exact h.bytes

theorem blob_iff (tag : Nat) (accept : List Nat → Bool)
    (bs tail xs : List Nat) :
    readBlob tag accept bs = some (xs,tail) ↔
      Allowed accept xs ∧ bs = blob tag xs ++ tail := by
  refine ⟨?_, by rintro ⟨h,rfl⟩; exact blob_roundtrip _ _ _ h _⟩
  intro h
  cases bs with
  | nil => contradiction
  | cons t bs =>
    by_cases ht : t = tag
    · subst t
      cases hr : Codec.readVL bs with
      | none => simp [readBlob, hr] at h
      | some pair =>
        obtain ⟨n, rest⟩ := pair
        obtain ⟨bound,rfl⟩ := (Codec.vl_iff _ _ _).mp hr
        simp [readBlob, hr] at h
        obtain ⟨⟨hle,hbs,hok⟩,rfl,rfl⟩ := h
        have len : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
        exact ⟨⟨by rwa [len],hbs,hok⟩,by simp [blob,len,List.append_assoc]⟩
    · simp [readBlob,ht] at h

def bindR {α β : Type} (r : Reader α) (f : α → Reader β) : Reader β :=
  fun bs => match r bs with
    | none => none
    | some (x,tail) => f x tail

theorem bindR_iff {α β : Type} (r : Reader α) (f : α → Reader β)
    (bs tail : List Nat) (y : β) :
    bindR r f bs = some (y,tail) ↔
      ∃ x rest, r bs = some (x,rest) ∧ f x rest = some (y,tail) := by
  cases h : r bs with
  | none => simp [bindR,h]
  | some pair =>
    obtain ⟨x,s⟩ := pair
    simp [bindR,h]
    exact ⟨fun h' => ⟨x,s,⟨rfl,rfl⟩,h'⟩, by rintro ⟨_,_,⟨rfl,rfl⟩,h'⟩; exact h'⟩

def headBytes : List Nat := [0x12,0,0,0x24]

def body (p : Packet) (signature : List Nat) : List Nat :=
  putBE 4 p.seq ++ (amountField false p.amount ++ (amountField true p.fee ++
    (blob 0x73 p.key ++ (signature ++ (accountField false p.src ++ accountField true p.dst)))))

def encode (p : Packet) : List Nat := headBytes ++ body p (blob 0x74 p.sig)

def signingBytes (p : Packet) : List Nat :=
  [0x53,0x54,0x58,0] ++ headBytes ++ body p []

structure Valid (p : Packet) : Prop where
  seq : p.seq < 2^32
  amount : legal false p.amount
  fee : legal true p.fee
  key : Allowed keyOK p.key
  sig : Allowed sigOK p.sig
  src : goodID p.src
  dst : goodID p.dst
  distinct : p.src ≠ p.dst
  limit : (encode p).length ≤ 918744

def reader (slot : Reader (List Nat)) : Reader Packet :=
  bindR (getBE 4) fun n =>
  bindR (readAmountField false) fun a =>
  bindR (readAmountField true) fun f =>
  bindR (readBlob 0x73 keyOK) fun k =>
  bindR slot fun s =>
  bindR (readAccountField false) fun x =>
  bindR (readAccountField true) fun y =>
  fun rest => if x = y then none else some (⟨n,a,f,k,s,x,y⟩,rest)

def decode (bs : List Nat) : Option Packet :=
  if bs.length ≤ 918744 ∧ bs.take 4 = headBytes then
    match reader (readBlob 0x74 sigOK) (bs.drop 4) with
    | some (p,[]) => some p
    | _ => none
  else none

theorem reader_roundtrip {p : Packet} (h : Valid p) (slot : Reader (List Nat))
    (bytes value : List Nat) (hs : ∀ tail, slot (bytes ++ tail) = some (value,tail)) :
    ∀ tail, reader slot (body p bytes ++ tail) = some ({p with sig := value},tail) := by
  intro tail
  have bound : p.seq < 256^4 := h.seq
  simp only [reader, body, bindR, List.append_assoc, getBE_roundtrip _ _ bound,
    amountField_roundtrip _ _ h.amount, amountField_roundtrip _ _ h.fee,
    blob_roundtrip _ _ _ h.key, hs, accountField_roundtrip _ _ h.src, accountField_roundtrip _ _ h.dst,
    if_neg h.distinct]

theorem decode_encode {p : Packet} (h : Valid p) : decode (encode p) = some p := by
  have parse := reader_roundtrip h (readBlob 0x74 sigOK) (blob 0x74 p.sig) p.sig
    (blob_roundtrip _ _ _ h.sig) []
  rw [List.append_nil] at parse
  change reader _ _ = some (p,[]) at parse
  have first : (encode p).take 4 = headBytes := by simp [encode,headBytes]
  have rest : (encode p).drop 4 = body p (blob 0x74 p.sig) := by simp [encode,headBytes]
  simp only [decode, if_pos (And.intro h.limit first), rest, parse]

theorem decode_iff (bs : List Nat) (p : Packet) :
    decode bs = some p ↔ Valid p ∧ bs = encode p := by
  refine ⟨?_, by rintro ⟨h,rfl⟩; exact decode_encode h⟩
  intro h
  unfold decode at h
  split at h
  · rename_i guard
    obtain ⟨limit,head⟩ := guard
    split at h
    · rename_i q parse
      obtain rfl := Option.some.inj h
      have parts : bs = headBytes ++ bs.drop 4 := by rw [← head,List.take_append_drop]
      simp only [reader, bindR_iff] at parse
      obtain ⟨n,t1,h1,a,t2,h2,f,t3,h3,k,t4,h4,s,t5,h5,x,t6,h6,y,t7,h7,done⟩ := parse
      split at done
      · contradiction
      · rename_i ne
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
        obtain ⟨seq,e1⟩ := (getBE_iff _ _ _ _).mp h1
        obtain ⟨amt,e2⟩ := (amountField_iff _ _ _ _).mp h2
        obtain ⟨fee,e3⟩ := (amountField_iff _ _ _ _).mp h3
        obtain ⟨key,e4⟩ := (blob_iff _ _ _ _ _).mp h4
        obtain ⟨sig,e5⟩ := (blob_iff _ _ _ _ _).mp h5
        obtain ⟨src,e6⟩ := (accountField_iff _ _ _ _).mp h6
        obtain ⟨dst,e7⟩ := (accountField_iff _ _ _ _).mp h7
        rw [e1,e2,e3,e4,e5,e6,e7,List.append_nil] at parts
        rw [parts] at limit
        exact ⟨⟨seq,amt,fee,key,sig,src,dst,ne,limit⟩,parts⟩
    · contradiction
  · contradiction

theorem encode_injective {p q : Packet} (hp : Valid p) (hq : Valid q)
    (eq : encode p = encode q) : p = q := by
  have h := congrArg decode eq
  simpa only [decode_encode hp,decode_encode hq,Option.some.injEq] using h

def unsigned (p : Packet) : Packet := {p with sig := []}

def skipSignature : Reader (List Nat) := fun tail => some ([],tail)

theorem signing_iff {p q : Packet} (hp : Valid p) (hq : Valid q) :
    signingBytes p = signingBytes q ↔ unsigned p = unsigned q := by
  unfold signingBytes
  rw [List.append_cancel_left_eq]
  constructor
  · intro heq
    have h := congrArg (reader skipSignature) heq
    have rp := reader_roundtrip hp skipSignature [] [] (fun _ => rfl) []
    have rq := reader_roundtrip hq skipSignature [] [] (fun _ => rfl) []
    rw [List.append_nil] at rp rq
    rw [rp,rq] at h
    exact (Prod.mk.inj (Option.some.inj h)).1
  · intro heq
    have h := congrArg (fun x => body x []) heq
    exact h

theorem release_fields (p : Packet) :
    encode p =
      Codec.field 1 2 ++ putBE 2 0 ++ Codec.field 2 4 ++ putBE 4 p.seq ++
      Codec.field 6 1 ++ amount p.amount ++ Codec.field 6 8 ++ amount p.fee ++
      Codec.field 7 3 ++ Codec.vl p.key.length ++ p.key ++
      Codec.field 7 4 ++ Codec.vl p.sig.length ++ p.sig ++
      Codec.field 8 1 ++ account (some p.src) ++
      Codec.field 8 3 ++ account (some p.dst) := by
  simp only [encode, body, List.append_assoc, amountField, accountField, blob,
    List.cons_append]
  rfl

theorem blob_bytes (tag : Nat) (ht : tag < 256) {accept : List Nat → Bool}
    {xs : List Nat} (h : Allowed accept xs) : ∀ b ∈ blob tag xs, b < 256 := by
  simp only [blob,List.forall_mem_cons,List.forall_mem_append]
  exact ⟨ht,(Codec.vl_wellformed _ h.size).1,h.bytes⟩

theorem packet_bytes {p : Packet} (h : Valid p) : ∀ b ∈ encode p, b < 256 := by
  simp only [encode, body, List.forall_mem_append]
  have a := field_sizes false false p.amount p.src
  have b := field_sizes true true p.fee p.dst
  exact ⟨by decide,putBE_bytes _ _,a.2.2.1,b.2.2.1,blob_bytes _ (by decide) h.key,
    blob_bytes _ (by decide) h.sig,a.2.2.2,b.2.2.2⟩

theorem signing_bytes {p : Packet} (h : Valid p) : ∀ b ∈ signingBytes p, b < 256 := by
  simp only [signingBytes, body, List.nil_append, List.forall_mem_append]
  have a := field_sizes false false p.amount p.src
  have b := field_sizes true true p.fee p.dst
  exact ⟨⟨by decide,by decide⟩,putBE_bytes _ _,a.2.2.1,b.2.2.1,blob_bytes _ (by decide) h.key,
    a.2.2.2,b.2.2.2⟩

theorem lengths {p : Packet} (h : Valid p) :
    (encode p).length = 106 + (Codec.vl p.sig.length).length + p.sig.length ∧
    (signingBytes p).length = 109 := by
  have hk : p.key.length = 33 := by
    have key := h.key.ok
    simp only [keyOK,Bool.and_eq_true,beq_iff_eq] at key
    exact key.1
  have a := field_sizes false false p.amount p.src
  have b := field_sizes true true p.fee p.dst
  have vl33 : (Codec.vl 33).length = 1 := rfl
  simp only [encode, signingBytes, body, headBytes, blob, List.length_append, List.length_cons,
    List.length_nil, putBE_length, a.1, b.1, a.2.1, b.2.1, hk, vl33]
  exact ⟨by omega,trivial⟩

theorem size_bounds {p : Packet} (h : Valid p) :
    32 ≤ (encode p).length ∧ (encode p).length ≤ 918744 := by
  exact ⟨by rw [(lengths h).1]; omega,h.limit⟩

theorem rejects_suffix {p : Packet} (hp : Valid p) (suffix : List Nat) (hne : suffix ≠ []) :
    decode (encode p ++ suffix) = none := by
  have extended := reader_roundtrip hp (readBlob 0x74 sigOK) (blob 0x74 p.sig) p.sig
    (blob_roundtrip _ _ _ hp.sig) suffix
  have rest : (encode p ++ suffix).drop 4 = body p (blob 0x74 p.sig) ++ suffix := by
    simp [encode,headBytes]
  unfold decode
  split
  · rw [rest,extended]
    cases suffix with
    | nil => contradiction
    | cons x xs => rfl
  · rfl

/-- A byte-level witness. Both the key and signature are dummy data. -/
def fixture : Packet :=
  ⟨1,1000000,12,0xed :: List.replicate 32 0,List.replicate 64 0,1,2⟩

def fixtureBytes : List Nat :=
  [0x12,0,0, 0x24,0,0,0,1,
   0x61,0x40,0,0,0,0,0x0f,0x42,0x40,
   0x68,0x40,0,0,0,0,0,0,12,
   0x73,33,0xed] ++ List.replicate 32 0 ++ [0x74,64] ++ List.replicate 64 0 ++
   [0x81,20] ++ List.replicate 19 0 ++ [1,0x83,20] ++ List.replicate 19 0 ++ [2]

theorem fixture_recognized : Valid fixture ∧ fixtureBytes = encode fixture := by
  have eq : fixtureBytes = encode fixture := by rfl
  refine ⟨⟨by decide, by unfold legal; decide, by unfold legal; decide, ?_, ?_, by unfold goodID; decide, by unfold goodID; decide, by decide, ?_⟩,eq⟩
  · exact ⟨by decide,by simp [fixture],by decide⟩
  · exact ⟨by decide,by simp [fixture],by decide⟩
  · rw [← eq]
    simp only [fixtureBytes, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    decide

#print axioms fixture_recognized
#print axioms decode_iff
#print axioms encode_injective
#print axioms signing_iff
#print axioms release_fields
#print axioms size_bounds
#print axioms rejects_suffix

end XRPL.PaymentPacket
