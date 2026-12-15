import BridgeMessage
import BridgeAttest
import SignedClose

/-! Native witness verification after successful field extraction. The two
    signature primitives and the account derived from a public key are parameters. -/
namespace XRPL.BridgeSignature
open BridgeMessage (Message Kind Valid wire)
open SignedClose (Primitives verify)
open BridgeWitness (Vote)
open FlightKey (Bytes be)
open SignatureEncoding (passes Full)

structure Envelope where
  msg : Message
  signer : Nat
  publicKey : List Nat
  signature : List Nat

def destination : Kind → Option Nat
  | .claim k => k
  | .create _ d => some d

def pool : Kind → Option Int
  | .claim _ => none
  | .create r _ => some r

def vote (q : Primitives) (x : Envelope) : Vote :=
  ⟨x.signer,q.account x.publicKey,x.msg.shared.rewardAccount,
   ⟨x.msg.value,x.msg.shared.locking,destination x.msg.kind,pool x.msg.kind,0,0⟩⟩

def legal (x : Int) := decide (x.natAbs ≤ 100000000000000000)

def facts (q : Primitives) (x : Envelope) : BridgeAttest.Facts :=
  ⟨PaymentPacket.keyOK x.publicKey,FlightKey.weak x.publicKey,true,
    verify q x.publicKey x.signature (wire x.msg),legal x.msg.value,
    (pool x.msg.kind).all legal,0⟩

def check (cleanup : Bool) (q : Primitives) (x : Envelope) : Int :=
  BridgeAttest.preflight cleanup (facts q x) (vote q x)

def digest (m : Message) := SHAHalf.hash (TxMap.bytes (wire m))

def Signed (q : Primitives) (x : Envelope) : Prop :=
  if x.publicKey.head? = some 0xed then
    x.signature.length = 64 ∧
    be (x.signature.drop 32).reverse < 2^252 + 27742317777372353535851937790883648493 ∧
    q.edwards x.publicKey.tail (wire x.msg) x.signature = true
  else
    (x.publicKey.head? = some 2 ∨ x.publicKey.head? = some 3) ∧
    Full x.signature ∧ q.secp x.publicKey (digest x.msg) x.signature = true

def Accepted (cleanup : Bool) (q : Primitives) (x : Envelope) : Prop :=
  PaymentPacket.keyOK x.publicKey = true ∧
  (cleanup = true → x.publicKey.head? = some 0xed →
      x.publicKey ∉ FlightKey.points ∧ FlightKey.Reduced x.publicKey) ∧
  Signed q x ∧ 0 < x.msg.value ∧ x.msg.value ≤ 100000000000000000 ∧
  ∀ r, pool x.msg.kind = some r → r.natAbs ≤ 100000000000000000

variable {m n : Message} {q : Primitives} {x : Envelope} {cleanup : Bool}

theorem digest_input (m : Message) :
    (TxMap.bytes (wire m)).map Fin.val = wire m :=
  TxMap.bytes_exact (BridgeMessage.wire_bytes _)

theorem digest_bound (h : Valid m) (g : Valid n) (same : digest m = digest n) :
    m = n ∨ DigestBridge.HalfCollision (TxMap.bytes (wire m)) (TxMap.bytes (wire n)) := by
  by_cases eq : m = n
  · exact .inl eq
  refine .inr ⟨?_,(DigestBridge.half_eq ..).mp same⟩
  intro bytes
  have w := congrArg (List.map Fin.val) bytes
  rw [digest_input,digest_input] at w
  exact eq ((BridgeMessage.binding h g).mp w)

theorem encoded (bytes : Bytes x.signature)
    (key : PaymentPacket.keyOK x.publicKey = true) :
    (facts q x).verified = true ↔ Signed q x := by
  by_cases edkey : x.publicKey.head? = some 0xed
  · simp [facts,verify,passes,key,edkey,Signed,SignatureEncoding.ed_iff bytes,and_assoc]
  have prefixOK : x.publicKey.head? = some 2 ∨ x.publicKey.head? = some 3 := by
    simp [PaymentPacket.keyOK,edkey] at key
    exact key.2
  simp [facts,verify,passes,key,edkey,Signed,digest,prefixOK,SignatureEncoding.full_iff]

theorem amounts_iff (k : Kind) :
    ((pool k).isSome = true → (pool k).all legal = true) ↔
    ∀ r, pool k = some r → r.natAbs ≤ 100000000000000000 := by
  cases k <;> simp [pool,legal]

theorem check_iff (keyBytes : Bytes x.publicKey) (sigBytes : Bytes x.signature) :
    check cleanup q x = 0 ↔ Accepted cleanup q x := by
  rw [check,BridgeAttest.preflight_iff]
  constructor
  · rintro ⟨⟨key,weak,_⟩,verified,amt,fee,pos,_⟩
    refine ⟨key,fun enabled => (FlightKey.acceptable keyBytes key).mp (weak enabled),
      (encoded sigBytes key).mp verified,pos,?_,(amounts_iff x.msg.kind).mp fee⟩
    change legal x.msg.value = true at amt
    rw [legal,decide_eq_true_eq] at amt
    omega
  rintro ⟨key,weak,verified,pos,amount,reward⟩
  refine ⟨⟨key,fun enabled => (FlightKey.acceptable keyBytes key).mpr (weak enabled),rfl⟩,
    (encoded sigBytes key).mpr verified,?_,(amounts_iff x.msg.kind).mpr reward,pos,rfl⟩
  change legal x.msg.value = true
  rw [legal,decide_eq_true_eq]
  omega

theorem native_value (ok : check cleanup q x = 0) :
    NativeWire.fitsXRP x.msg.value ∧
    ∀ r, pool x.msg.kind = some r → NativeWire.fitsXRP r := by
  obtain ⟨_,_,amt,fee,_⟩ := BridgeAttest.preflight_iff.mp ok
  change legal x.msg.value = true at amt
  rw [legal,decide_eq_true_eq] at amt
  refine ⟨by unfold NativeWire.fitsXRP; omega,?_⟩
  intro r eq
  have h := (amounts_iff x.msg.kind).mp fee r eq
  unfold NativeWire.fitsXRP
  omega

end XRPL.BridgeSignature
