import DirectoryChain
import OfferIndex

/-! Owner and book directory address words. Page zero is the root. -/
namespace XRPL.DirectoryAddress
open DirectoryChain (Dir)
open OfferIndex (page owner)
open NativeWire (putBE getBE)

def root : Dir → Nat
  | .owner a => owner a
  | .book b => b

def number (d : Dir) (i : Nat) := page (root d) i
def encode (d : Dir) (i : Nat) := putBE 32 (number d i)

def Sized : Dir → Prop
  | .owner a => a < 256^20
  | .book b => b < 256^32

theorem at_ref (d : Dir) (i : Nat) : OfferIndex.address (d.ref i) = number d i := by
  cases d <;> rfl

theorem at_zero (d : Dir) : number d 0 = root d := rfl

theorem root_width {d : Dir} (h : Sized d) : root d < 256^32 := by
  cases d with
  | owner a => exact CredDomainKeys.bounded (SHAHalf.hash (OfferIndex.ownerInput a))
  | book b => exact h

theorem width {d : Dir} (h : Sized d) (i : Nat) : number d i < 256^32 :=
  OfferIndex.page_width (root d) i (root_width h)

theorem read {d : Dir} (h : Sized d) (i : Nat) (t : List Nat) :
    getBE 32 (encode d i ++ t) = some (number d i,t) :=
  NativeWire.getBE_roundtrip _ _ (width h i) _

theorem equal {a b : Dir} {i j : Nat} (ha : Sized a) (hb : Sized b) :
    encode a i = encode b j ↔ number a i = number b j := by
  constructor
  · intro eq
    have hit := read ha i []
    rw [eq,read hb] at hit
    exact (Prod.mk.inj (Option.some.inj hit.symm)).1
  · exact congrArg (putBE 32)

theorem owner_word (a : Nat) : encode (.owner a) 0 =
    (List.ofFn (SHAHalf.hash (OfferIndex.ownerInput a))).map Fin.val := by
  have h := (PayEncoding.put_number (List.ofFn (SHAHalf.hash (OfferIndex.ownerInput a)))).2
  rw [List.length_ofFn] at h
  exact h

theorem leaf_word {i : Nat} (hi : i ≠ 0) (d : Dir) :
    encode d i = (List.ofFn (SHAHalf.hash (OfferIndex.pageInput (root d) i))).map Fin.val := by
  have h := (PayEncoding.put_number (List.ofFn
    (SHAHalf.hash (OfferIndex.pageInput (root d) i)))).2
  rw [List.length_ofFn] at h
  rw [encode,number,page,if_neg hi]
  exact h

theorem page_binding {a b : Dir} {i j : Nat} (ha : Sized a) (hb : Sized b)
    (hi : 0 < i ∧ i < 256^8) (hj : 0 < j ∧ j < 256^8)
    (eq : encode a i = encode b j) :
    (root a = root b ∧ i = j) ∨
      (OfferIndex.pageInput (root a) i ≠ OfferIndex.pageInput (root b) j ∧
       SHAHalf.hash (OfferIndex.pageInput (root a) i) =
        SHAHalf.hash (OfferIndex.pageInput (root b) j)) := by
  by_cases h : OfferIndex.pageInput (root a) i = OfferIndex.pageInput (root b) j
  · exact .inl (OfferIndex.node_injective (root_width ha) (root_width hb) hi.2 hj.2 h)
  have q := (equal ha hb).mp eq
  rw [number,number,page,page,if_neg (Nat.ne_of_gt hi.1),if_neg (Nat.ne_of_gt hj.1)] at q
  exact .inr ⟨h,CredDomainKeys.unsigned_injective q⟩

end XRPL.DirectoryAddress
