import DirectorySlots
import DirectoryIndexes

/-! DirectoryNode template in field order. Optional fixed-width words are
    retained with their presence bits. Typed pages use DirectoryBuild. -/
namespace XRPL.DirectoryRecord
open DirectorySlots (Cell Tag format values Fits Good pack parse)
open OracleWire (Bytes word readWord read_word)
open PaymentPacket (Reader bindR)
open NativeWire (putBE putBE_bytes)

structure Record where
  flags : Nat := 0
  previousLedger : Option Nat := none
  next : Option Nat := none
  prev : Option Nat := none
  exchangeRate : Option Nat := none
  previousID : Option Nat := none
  root : Nat
  nftID : Option Nat := none
  domain : Option Nat := none
  owner : Option Nat := none
  sponsor : Option Nat := none
  paysCurrency : Option Nat := none
  paysIssuer : Option Nat := none
  getsCurrency : Option Nat := none
  getsIssuer : Option Nat := none
  indexes : List Nat
  paysMPT : Option Nat := none
  getsMPT : Option Nat := none
  deriving DecidableEq, Repr

def page (r : Record) : DirectoryChain.Page := ⟨r.prev.getD 0,r.next.getD 0,r.indexes⟩

def first (r : Record) : List Cell :=
  [(([0x25],4),r.previousLedger),(([0x31],8),r.next),(([0x32],8),r.prev),
   (([0x36],8),r.exchangeRate),(([0x55],32),r.previousID)]

def second (r : Record) : List Cell :=
  [(([0x5a],32),r.nftID),(([0x50,34],32),r.domain),(([0x82,20],20),r.owner),
   (([0x80,27,20],20),r.sponsor),(([1,17],20),r.paysCurrency),(([2,17],20),r.paysIssuer),
   (([3,17],20),r.getsCurrency),(([4,17],20),r.getsIssuer)]

def third (r : Record) : List Cell :=
  [(([3,21],24),r.paysMPT),(([4,21],24),r.getsMPT)]

def blank : Record := {root := 0, indexes := []}
def start := format (first blank)
def middle := format (second blank)
def finish := format (third blank)

abbrev Valid (r : Record) :=
  r.flags < 256^4 ∧ r.root < 256^32 ∧ DirectoryIndexes.Valid r.indexes ∧
  Fits (first r) ∧ Fits (second r) ∧ Fits (third r)

theorem release_headers :
    Codec.field 1 1 ++ putBE 2 100 ++ Codec.field 2 2 = [0x11,0,0x64,0x22] ∧
    start = [(Codec.field 2 5,4),(Codec.field 3 1,8),(Codec.field 3 2,8),
      (Codec.field 3 6,8),(Codec.field 5 5,32)] ∧ Codec.field 5 8 = [0x58] ∧
    middle = [(Codec.field 5 10,32),(Codec.field 5 34,32),(Codec.field 8 2 ++ Codec.vl 20,20),
      (Codec.field 8 27 ++ Codec.vl 20,20),(Codec.field 17 1,20),(Codec.field 17 2,20),
      (Codec.field 17 3,20),(Codec.field 17 4,20)] ∧
    finish = [(Codec.field 21 3,24),(Codec.field 21 4,24)] := by decide

theorem tags : Good start [0x58] ∧ Good middle [1,19] ∧ Good finish [] := by decide

def encode (r : Record) : Bytes :=
  word [0x11,0,0x64,0x22] 4 r.flags ++ pack (first r) ++ word [0x58] 32 r.root ++
    pack (second r) ++ DirectoryIndexes.encode r.indexes ++ pack (third r)

def reader : Reader Record :=
  bindR (readWord [0x11,0,0x64,0x22] 4) fun fl =>
  bindR (parse start) fun f =>
  bindR (readWord [0x58] 32) fun root =>
  bindR (parse middle) fun s =>
  bindR DirectoryIndexes.reader fun ids =>
  bindR (parse finish) fun l t =>
    match f,s,l with
    | [ledger,next,prev,rate,id],[nft,domain,owner,sponsor,pc,pi,gc,gi],[pt,gt] =>
      some (⟨fl,ledger,next,prev,rate,id,root,nft,domain,owner,sponsor,pc,pi,gc,gi,ids,pt,gt⟩,t)
    | _,_,_ => none

theorem roundtrip {r : Record} (h : Valid r) : reader (encode r) = some (r,[]) := by
  obtain ⟨fl,root,ids,f,s,l⟩ := h
  have read1 (t : Bytes) : parse start (pack (first r) ++ (word [0x58] 32 r.root ++ t)) =
      some (values (first r),word [0x58] 32 r.root ++ t) := by
    simp only [word,List.append_assoc]
    exact DirectorySlots.parse_ok f tags.1 _ (by simp)
  have read2 (t : Bytes) :
      parse middle (pack (second r) ++ (DirectoryIndexes.encode r.indexes ++ t)) =
      some (values (second r),DirectoryIndexes.encode r.indexes ++ t) := by
    simp only [DirectoryIndexes.encode,List.append_assoc]
    exact DirectorySlots.parse_ok s tags.2.1 _ (by simp)
  have read3 : parse finish (pack (third r)) = some (values (third r),[]) :=
    DirectorySlots.parse_end l tags.2.2
  simp only [reader,encode,List.append_assoc,bindR,read_word fl,read1,read_word root,
    read2,DirectoryIndexes.roundtrip ids,read3]
  rfl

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

theorem decode_encode {r : Record} (h : Valid r) : decode (encode r) = some r :=
  decode_iff.mpr ⟨h,rfl⟩

theorem injective {r s : Record} (hr : Valid r) (hs : Valid s) (eq : encode r = encode s) :
    r = s := by
  have h := roundtrip hr
  rw [eq,roundtrip hs] at h
  exact (Prod.mk.inj (Option.some.inj h.symm)).1

theorem bytes (r : Record) : ∀ b ∈ encode r, b < 256 := by
  have h1 : ∀ t ∈ start, ∀ b ∈ t.1, b < 256 := by decide
  have h2 : ∀ t ∈ middle, ∀ b ∈ t.1, b < 256 := by decide
  have h3 : ∀ t ∈ finish, ∀ b ∈ t.1, b < 256 := by decide
  simp only [encode,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,putBE_bytes _ _,DirectorySlots.bytes h1,by decide,putBE_bytes _ _,
    DirectorySlots.bytes h2,DirectoryIndexes.bytes _,DirectorySlots.bytes h3⟩

end XRPL.DirectoryRecord
