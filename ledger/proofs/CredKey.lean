import CredRecord
import OracleKey
import CredDomainKeys

/-! The Credential keylet uses the raw type bytes with no VL length.
    Re-read the three identifying fields after authenticating the payload. -/
namespace XRPL.CredKey
open OracleWire (Bytes word readWord read_word)
open CredRecord (Record Valid encode decode)
open SHAMap (Blob Tree Hash Key Digest Node lookup verifyProofPath root walk NoCollision)
open NativeWire (putBE getBE getBE_roundtrip)

def input (k : CredActions.Key) : Bytes :=
  word [0,0x44] 20 k.1 ++ putBE 20 k.2.1 ++ k.2.2

def readInput (bs : Bytes) : Option CredActions.Key := do
  let (s,t) ← readWord [0,0x44] 20 bs
  let (i,kind) ← getBE 20 t
  return (s,i,kind)

def key (h : Hash) (k : CredActions.Key) : Key := h (TxMap.bytes (input k))

abbrev Fits (k : CredActions.Key) :=
  k.1 < 256^20 ∧ k.2.1 < 256^20 ∧ CredRecord.TypeOK k.2.2

variable {k q : CredActions.Key} {h : Hash} {s t : Tree} {r : Record} {bs : Blob}

theorem input_fields (k : CredActions.Key) :
    input k = putBE 2 0x44 ++ putBE 20 k.1 ++ putBE 20 k.2.1 ++ k.2.2 := rfl

theorem fits (v : Valid r) : Fits r.row.key := by
  obtain ⟨_,_,_,_,_,_,kind,i,s,_⟩ := v
  exact ⟨s,i,kind⟩

theorem input_width (v : Fits k) : 43 ≤ (input k).length ∧ (input k).length ≤ 106 := by
  have := v.2.2.1
  have := v.2.2.2.1
  simp only [input,word,List.length_append,NativeWire.putBE_length,List.length_cons,List.length_nil]
  omega

theorem input_bytes (v : Fits k) : (TxMap.bytes (input k)).map Fin.val = input k := by
  apply TxMap.bytes_exact
  simp only [input,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,NativeWire.putBE_bytes _ _,NativeWire.putBE_bytes _ _,v.2.2.2.2⟩

theorem input_ok (v : Fits k) : readInput (input k) = some k := by
  rw [readInput,input,List.append_assoc,read_word v.1]
  simp only [Option.bind_eq_bind,Option.some_bind,getBE_roundtrip _ _ v.2.1]
  rfl

theorem input_injective (v : Fits k) (w : Fits q) (same : input k = input q) : k = q := by
  have eq := input_ok v
  rw [same,input_ok w] at eq
  exact Option.some.inj eq.symm

theorem key_binding (v : Fits k) (w : Fits q) (same : key h k = key h q) :
    k = q ∨ (TxMap.bytes (input k) ≠ TxMap.bytes (input q) ∧
      h (TxMap.bytes (input k)) = h (TxMap.bytes (input q))) := by
  by_cases g : TxMap.bytes (input k) = TxMap.bytes (input q)
  · have eq := congrArg (List.map Fin.val) g
    rw [input_bytes v,input_bytes w] at eq
    exact .inl (input_injective v w eq)
  · exact .inr ⟨g,same⟩

def payload (r : Record) : Blob := TxMap.bytes (encode r)

theorem payload_exact (v : Valid r) : (payload r).map Fin.val = encode r :=
  TxMap.bytes_exact (CredRecord.encode_bytes v)

def decodeFor (k : CredActions.Key) (b : Blob) : Option Record := do
  let x ← decode (b.map Fin.val)
  if x.row.key = k then some x else none

theorem decodeFor_iff : decodeFor k bs = some r ↔
    Valid r ∧ r.row.key = k ∧ bs = payload r := by
  simp only [decodeFor,Option.bind_eq_bind,Option.bind_eq_some,CredRecord.decode_iff]
  constructor
  · rintro ⟨x,⟨ok,shape⟩,hit⟩
    split at hit
    · rename_i m
      obtain rfl := Option.some.inj hit
      exact ⟨ok,m,by rw [payload,← shape,OracleKey.restore]⟩
    · contradiction
  · rintro ⟨ok,m,rfl⟩
    exact ⟨r,⟨ok,payload_exact ok⟩,if_pos m⟩

theorem wrong_key (ne : r.row.key ≠ k) (v : Valid r) : decodeFor k (payload r) = none := by
  simp only [decodeFor,payload_exact v,CredRecord.decode_encode v,Option.bind_eq_bind,
    Option.some_bind,if_neg ne]

noncomputable def read (h : Hash) (s : Tree) (k : CredActions.Key) :=
  (lookup (key h k) 0 s).bind (decodeFor k)

noncomputable def check (h : Hash) (k : CredActions.Key) (digest : Digest) (path : List Node) :=
  (verifyProofPath h (key h k) digest path).bind (decodeFor k)

theorem read_iff : read h s k = some r ↔
    Valid r ∧ r.row.key = k ∧ lookup (key h k) 0 s = some (payload r) := by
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

end XRPL.CredKey
