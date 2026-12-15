import OfferCancel
import CredDomainKeys
import TicketBook

/-! Offer, owner directory and leaf page key preimages. -/
namespace XRPL.OfferIndex
open OfferCancel
open SHAMap (Blob Digest)
open RootCodec (word read_word)
open CredDomainKeys (unsigned bounded unsigned_injective)

def input (k : Key) : Blob :=
  [0,0x6f] ++ (word 20 k.1).toList ++ (word 4 k.2).toList

def digest (k : Key) : Digest := SHAHalf.hash (input k)

def number (k : Key) : Nat := unsigned (digest k)

def ownerInput (a : Nat) : Blob := [0,0x4f] ++ (word 20 a).toList

def owner (a : Nat) : Nat := unsigned (SHAHalf.hash (ownerInput a))

def pageInput (root index : Nat) : Blob :=
  [0,0x64] ++ (word 32 root).toList ++ (word 8 index).toList

def page (root index : Nat) :=
  if index = 0 then root else unsigned (SHAHalf.hash (pageInput root index))

def address : Ref → Nat
  | .owner a i => page (owner a) i
  | .book k i => page k i

def At (k : Key) (old : Option Row) :=
  AtKey k old ∧ ∀ r, old = some r → r.index = number k

def Sized (k : Key) := k.1 < 2^160 ∧ k.2 < 2^32

variable {k j : Key} {r : Row} {a b index i : Nat}

theorem width (k : Key) : number k < 2^256 := bounded _

theorem number_iff : number k = number j ↔ digest k = digest j :=
  ⟨unsigned_injective,congrArg unsigned⟩

theorem bytes (k : Key) :
    (input k).map Fin.val = [0,111] ++ NativeWire.putBE 20 k.1 ++ NativeWire.putBE 4 k.2 ∧
    (input k).length = 26 ∧ List.ofFn (digest k) = (SHAHalf.full (input k)).take 32 := by
  refine ⟨?_,by simp [input],SHAHalf.hash_prefix _⟩
  simp [input,RootCodec.word_bytes,TxMap.bytes_exact (NativeWire.putBE_bytes _ _)]
  decide

theorem injective (x : Sized k) (y : Sized j) (eq : input k = input j) : k = j := by
  have same : TicketBook.preimage k.1 k.2 = TicketBook.preimage j.1 j.2 := by
    simp only [input,List.append_assoc,List.append_cancel_left_eq] at eq
    simp only [TicketBook.preimage,List.append_assoc,eq]
  have pair := TicketBook.preimage_injective x.1 y.1 x.2 y.2 same
  exact Prod.ext pair.1 pair.2

theorem unique (x : Sized k) (y : Sized j)
    (binding : digest k = digest j → input k = input j) :
    number k = number j ↔ k = j :=
  ⟨fun eq => injective x y (binding (number_iff.mp eq)),congrArg number⟩

theorem page_zero (root : Nat) : page root 0 = root := rfl

theorem page_width (root i : Nat) (fit : root < 2^256) : page root i < 2^256 := by
  unfold page
  split
  · exact fit
  exact bounded _

theorem separated (k : Key) (a i : Nat) : input k ≠ TicketBook.preimage a i ∧
    input k ≠ ownerInput a ∧ input k ≠ pageInput a i ∧ input k ≠ SHAHalf.accountInput a := by
  simp [input,TicketBook.preimage,ownerInput,pageInput,SHAHalf.accountInput]

theorem sizes (a i : Nat) : (ownerInput a).length = 22 ∧ (pageInput a i).length = 42 := by
  simp [ownerInput,pageInput]

theorem owner_injective (ha : a < 2^160) (hb : b < 2^160)
    (eq : ownerInput a = ownerInput b) : a = b := by
  simp only [ownerInput,List.append_cancel_left_eq] at eq
  have left := read_word 20 a ha []
  rw [eq,read_word 20 b hb] at left
  exact left.symm

theorem node_injective (ha : a < 2^256) (hb : b < 2^256) (hi : i < 2^64)
    (hindex : index < 2^64) (eq : pageInput a i = pageInput b index) :
    a = b ∧ i = index := by
  simp only [pageInput,List.append_assoc,List.append_cancel_left_eq] at eq
  have left := read_word 32 a ha (word 8 i).toList
  rw [eq,read_word 32 b hb] at left
  subst b
  rw [List.append_cancel_left_eq] at eq
  have right := read_word 8 i hi []
  rw [eq,read_word 8 index hindex] at right
  exact ⟨rfl,right.symm⟩

end XRPL.OfferIndex
