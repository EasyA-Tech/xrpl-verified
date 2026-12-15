import OracleRecord
import OracleRow
import TxMap

/-! Keylet preimages and a strict reader at the SHAMap payload boundary.
    An omitted document field is allowed on older records. -/
namespace XRPL.OracleKey
open OracleWire (Bytes word readWord read_word)
open OracleRecord (Record Valid encode decode)
open SHAMap (Blob Tree Hash Key Digest Node lookup verifyProofPath root walk NoCollision)
open NativeWire (putBE getBE getBE_roundtrip)

def input (owner id : Nat) : Bytes := word [0,0x52] 20 owner ++ putBE 4 id
def readInput : PaymentPacket.Reader (Nat × Nat) :=
  PaymentPacket.bindR (readWord [0,0x52] 20) fun a =>
  PaymentPacket.bindR (getBE 4) fun d t => some ((a,d),t)

def key (h : Hash) (owner id : Nat) : Key := h (TxMap.bytes (input owner id))

theorem input_fields (a d : Nat) :
    input a d = putBE 2 0x52 ++ putBE 20 a ++ putBE 4 d := rfl

theorem input_width (a d : Nat) : (input a d).length = 26 := by simp [input,word]

theorem input_bytes (a d : Nat) : (TxMap.bytes (input a d)).map Fin.val = input a d := by
  apply TxMap.bytes_exact
  simp only [input,word,List.forall_mem_append]
  exact ⟨⟨by decide,NativeWire.putBE_bytes _ _⟩, NativeWire.putBE_bytes _ _⟩

variable {a d a' d' : Nat} {h : Hash} {s t : Tree} {r : Record} {bs : Blob}

theorem input_ok (ha : a < 256^20) (hd : d < 256^4) (tail : Bytes) :
    readInput (input a d ++ tail) = some ((a,d),tail) := by
  simp only [readInput,input,PaymentPacket.bindR,List.append_assoc,read_word ha,
    getBE_roundtrip _ _ hd]

theorem input_injective (ha : a < 256^20) (hd : d < 256^4)
    (hb : a' < 256^20) (he : d' < 256^4) (same : input a d = input a' d') :
    a = a' ∧ d = d' := by
  have g := input_ok ha hd []
  rw [same,input_ok hb he] at g
  exact Prod.mk.inj (Prod.mk.inj (Option.some.inj g.symm)).1

theorem key_binding (ha : a < 256^20) (hd : d < 256^4)
    (hb : a' < 256^20) (he : d' < 256^4) (same : key h a d = key h a' d') :
    (a = a' ∧ d = d') ∨
    (TxMap.bytes (input a d) ≠ TxMap.bytes (input a' d') ∧
      h (TxMap.bytes (input a d)) = h (TxMap.bytes (input a' d'))) := by
  by_cases g : TxMap.bytes (input a d) = TxMap.bytes (input a' d')
  · have eq := congrArg (List.map Fin.val) g
    rw [input_bytes,input_bytes] at eq
    exact .inl (input_injective ha hd hb he eq)
  · exact .inr ⟨g,same⟩

def payload (r : Record) : Blob := TxMap.bytes (encode r)

theorem payload_exact (v : Valid r) : (payload r).map Fin.val = encode r :=
  TxMap.bytes_exact (OracleRecord.encode_bytes v)

def Matches (owner id : Nat) (r : Record) :=
  r.row.owner = owner ∧ (r.row.doc = none ∨ r.row.doc = some id)

def decodeFor (owner id : Nat) (b : Blob) : Option Record := do
  let x ← decode (b.map Fin.val)
  if x.row.owner = owner ∧ (x.row.doc = none ∨ x.row.doc = some id) then some x else none

theorem restore (data : Blob) : TxMap.bytes (data.map Fin.val) = data := by
  induction data with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,show TxMap.bytes (b.val :: bs.map Fin.val) =
      ⟨b.val%256,Nat.mod_lt _ (by decide)⟩ :: TxMap.bytes (bs.map Fin.val) by rfl,ih]
    exact congrArg (· :: bs) (Fin.ext (Nat.mod_eq_of_lt b.isLt))

theorem decodeFor_iff : decodeFor a d bs = some r ↔
    Valid r ∧ Matches a d r ∧ bs = payload r := by
  simp only [decodeFor,Option.bind_eq_bind,Option.bind_eq_some,OracleRecord.decode_iff]
  constructor
  · rintro ⟨x,⟨ok,shape⟩,hit⟩
    split at hit
    · rename_i m
      obtain rfl := Option.some.inj hit
      exact ⟨ok,m,by rw [payload,← shape,restore]⟩
    · contradiction
  · rintro ⟨ok,m,rfl⟩
    exact ⟨r,⟨ok,payload_exact ok⟩,if_pos m⟩

theorem well_accepted (v : Valid r) (w : OracleRow.Well a d r.row) :
    decodeFor a d (payload r) = some r := decodeFor_iff.mpr ⟨v,⟨w.1,w.2.1⟩,rfl⟩

theorem applied {x : OracleCheck.Packet} {env : OracleExec.Env}
    {old : Option OracleCheck.Row} (ok : OracleRow.AtKey x.account x.doc old)
    (hit : (OracleExec.set x old env).row = some r.row) (v : Valid r) :
    decodeFor x.account x.doc (payload r) = some r :=
  well_accepted v (OracleRow.set_preserves ok _ hit)

noncomputable def read (h : Hash) (s : Tree) (a d : Nat) :=
  (lookup (key h a d) 0 s).bind (decodeFor a d)

noncomputable def check (h : Hash) (a d : Nat) (digest : Digest) (path : List Node) :=
  (verifyProofPath h (key h a d) digest path).bind (decodeFor a d)

theorem read_iff : read h s a d = some r ↔
    Valid r ∧ Matches a d r ∧ lookup (key h a d) 0 s = some (payload r) := by
  simp only [read,Option.bind_eq_some,decodeFor_iff]
  constructor
  · rintro ⟨_,found,v,m,rfl⟩; exact ⟨v,m,found⟩
  · rintro ⟨v,m,found⟩; exact ⟨_,found,v,m,rfl⟩

theorem proof_complete :
    check h a d (root h s) (walk h (key h a d) 0 s).reverse = read h s a d := by
  rw [check,SHAMap.complete,read]

theorem proof_sound {path : List Node}
    (nc : NoCollision h (walk h (key h a d) 0 s) path.reverse)
    (hit : check h a d (root h s) path = some r) :
    path = (walk h (key h a d) 0 s).reverse ∧ read h s a d = some r := by
  obtain ⟨b,verified,found⟩ := Option.bind_eq_some.mp hit
  obtain ⟨same,opened⟩ := SHAMap.sound nc verified
  exact ⟨same,by rw [read,opened]; exact found⟩

theorem root_binding
    (nc : NoCollision h (walk h (key h a d) 0 s) (walk h (key h a d) 0 t))
    (same : root h s = root h t) :
    read h s a d = read h t a d := by rw [read,read,SHAMap.lookup_binding nc same]

end XRPL.OracleKey
