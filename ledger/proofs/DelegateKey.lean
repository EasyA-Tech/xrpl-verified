import DelegateRecord
import OracleKey
import SHAHalf

/-! Delegate keylet preimages, canonical values and authenticated lookups. -/
namespace XRPL.DelegateKey
open OracleWire (Bytes word readWord read_word)
open DelegateRecord (Record Valid pair encode decode)
open SHAMap (Blob Tree Hash Key Digest Node lookup verifyProofPath root walk NoCollision)
open NativeWire (putBE getBE getBE_roundtrip)

def input (k : DelegateSet.Key) : Bytes :=
  word [0,0x45] 20 k.1 ++ putBE 20 k.2

def readInput (bs : Bytes) : Option DelegateSet.Key := do
  let (a,t) ← readWord [0,0x45] 20 bs
  let (d,rest) ← getBE 20 t
  if rest.isEmpty then some (a,d) else none

def key (h : Hash) (k : DelegateSet.Key) : Key := h (TxMap.bytes (input k))

abbrev Fits (k : DelegateSet.Key) := k.1 < 256^20 ∧ k.2 < 256^20

variable {k q : DelegateSet.Key} {h : Hash} {s t : Tree} {r : Record} {bs : Blob}

theorem input_fields (k : DelegateSet.Key) :
    input k = putBE 2 0x45 ++ putBE 20 k.1 ++ putBE 20 k.2 := rfl

theorem fits (v : Valid r) : Fits (pair r.row) := by
  obtain ⟨_,_,_,_,_,account,auth,_⟩ := v
  exact ⟨account,auth⟩

theorem input_width (k : DelegateSet.Key) : (input k).length = 42 := by
  simp [input,word,NativeWire.putBE_length]

theorem input_bytes (k : DelegateSet.Key) : (TxMap.bytes (input k)).map Fin.val = input k := by
  apply TxMap.bytes_exact
  simp only [input,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,NativeWire.putBE_bytes _ _,NativeWire.putBE_bytes _ _⟩

theorem input_ok (v : Fits k) : readInput (input k) = some k := by
  have rest := getBE_roundtrip _ _ v.2 []
  rw [List.append_nil] at rest
  rw [readInput,input,read_word v.1]
  simp only [Option.bind_eq_bind,Option.some_bind,rest]
  rfl

theorem input_injective (v : Fits k) (w : Fits q) (same : input k = input q) : k = q := by
  have eq := input_ok v
  rw [same,input_ok w] at eq
  exact Option.some.inj eq.symm

theorem ordered_pair (v : Fits k) (distinct : k.1 ≠ k.2) :
    input k ≠ input (k.2,k.1) := by
  intro equal
  exact distinct (congrArg Prod.fst (input_injective v ⟨v.2,v.1⟩ equal))

theorem key_binding (v : Fits k) (w : Fits q) (same : key h k = key h q) :
    k = q ∨ (TxMap.bytes (input k) ≠ TxMap.bytes (input q) ∧
      h (TxMap.bytes (input k)) = h (TxMap.bytes (input q))) := by
  by_cases g : TxMap.bytes (input k) = TxMap.bytes (input q)
  · have eq := congrArg (List.map Fin.val) g
    rw [input_bytes,input_bytes] at eq
    exact .inl (input_injective v w eq)
  · exact .inr ⟨g,same⟩

theorem one_block (k : DelegateSet.Key) :
    (SHAHalf.blocks (TxMap.bytes (input k))).length = 1 := by
  have len := congrArg List.length (input_bytes k)
  rw [List.length_map,input_width] at len
  rw [(SHAHalf.blocks_exact _).1,len]
  decide

theorem concrete (k : DelegateSet.Key) :
    List.ofFn (key SHAHalf.hash k) = (SHAHalf.full (TxMap.bytes (input k))).take 32 :=
  SHAHalf.hash_prefix _

def payload (r : Record) : Blob := TxMap.bytes (encode r)

theorem payload_exact (r : Record) : (payload r).map Fin.val = encode r :=
  TxMap.bytes_exact DelegateRecord.encode_bytes

def decodeFor (k : DelegateSet.Key) (b : Blob) : Option Record := do
  let x ← decode (b.map Fin.val)
  if pair x.row = k then some x else none

theorem decodeFor_iff : decodeFor k bs = some r ↔
    Valid r ∧ pair r.row = k ∧ bs = payload r := by
  simp only [decodeFor,Option.bind_eq_bind,Option.bind_eq_some,DelegateRecord.decode_iff]
  constructor
  · rintro ⟨x,⟨ok,shape⟩,hit⟩
    split at hit
    · rename_i m
      obtain rfl := Option.some.inj hit
      exact ⟨ok,m,by rw [payload,← shape,OracleKey.restore]⟩
    · contradiction
  · rintro ⟨ok,m,rfl⟩
    exact ⟨r,⟨ok,payload_exact _⟩,if_pos m⟩

theorem wrong_key (ne : pair r.row ≠ k) (v : Valid r) : decodeFor k (payload r) = none := by
  simp only [decodeFor,payload_exact,DelegateRecord.decode_encode v,Option.bind_eq_bind,
    Option.some_bind,if_neg ne]

noncomputable def read (h : Hash) (s : Tree) (k : DelegateSet.Key) :=
  (lookup (key h k) 0 s).bind (decodeFor k)

noncomputable def check (h : Hash) (k : DelegateSet.Key) (digest : Digest) (path : List Node) :=
  (verifyProofPath h (key h k) digest path).bind (decodeFor k)

theorem read_iff : read h s k = some r ↔
    Valid r ∧ pair r.row = k ∧ lookup (key h k) 0 s = some (payload r) := by
  simp only [read,Option.bind_eq_some,decodeFor_iff]
  constructor
  · rintro ⟨_,found,v,m,rfl⟩; exact ⟨v,m,found⟩
  · rintro ⟨v,m,found⟩; exact ⟨_,found,v,m,rfl⟩

theorem proof_complete :
    check h k (root h s) (walk h (key h k) 0 s).reverse = read h s k := by
  rw [check,SHAMap.complete,read]

theorem proof_sound {path : List Node}
    (nc : NoCollision h (walk h (key h k) 0 s) path.reverse)
    (hit : check h k (root h s) path = some r) :
    path = (walk h (key h k) 0 s).reverse ∧ read h s k = some r := by
  obtain ⟨b,verified,found⟩ := Option.bind_eq_some.mp hit
  obtain ⟨same,opened⟩ := SHAMap.sound nc verified
  exact ⟨same,by rw [read,opened]; exact found⟩

theorem root_binding
    (nc : NoCollision h (walk h (key h k) 0 s) (walk h (key h k) 0 t))
    (same : root h s = root h t) :
    read h s k = read h t k := by rw [read,read,SHAMap.lookup_binding nc same]


end XRPL.DelegateKey
