import SignatureEncoding
import ValidatedClose
import RootVector

/-! Signature encoding, digest selection and the validated ledger. -/
namespace XRPL.SignedClose
open SignatureEncoding SHAMap ValidatedClose
open PaymentPacket (Packet)
open LedgerPayment (Config)
open SHAHalf (hash)
open FlightKey (be)

structure Primitives where
  account : List Nat → Nat
  secp : List Nat → Digest → List Nat → Bool
  edwards : List Nat → List Nat → List Nat → Bool

def verify (q : Primitives) (key sig msg : List Nat) :=
  passes key sig &&
    (if key.head? == some 0xed then q.edwards key.tail msg sig
     else q.secp key (hash (TxMap.bytes msg)) sig)

def config (q : Primitives) (prior : FeeSettings.Schedule) (rules : Activation.Rules) : Config :=
  ⟨q.account,verify q,prior,rules⟩

def digest (p : Packet) := SHAHalf.hash (TxMap.bytes (PaymentPacket.signingBytes p))

def Signed (q : Primitives) (p : Packet) :=
  if p.key.head? = some 0xed then
    p.sig.length = 64 ∧
    be (p.sig.drop 32).reverse < 2^252 + 27742317777372353535851937790883648493 ∧
    q.edwards p.key.tail (PaymentPacket.signingBytes p) p.sig = true
  else
    (p.key.head? = some 2 ∨ p.key.head? = some 3) ∧ Full p.sig ∧
    q.secp p.key (digest p) p.sig = true

variable {q : Primitives} {p : Packet} {network : Nat} {parent : Finality.Header}
  {t : Tree} {prior : FeeSettings.Schedule} {rules : Activation.Rules}
  {clock : Seal.Timing} {bs : List Nat} {ms : List Record.Mark} {b : Seal.Block}

theorem encoding (ok : PaymentPacket.Valid p) :
    verify q p.key p.sig (PaymentPacket.signingBytes p) = true ↔ Signed q p := by
  by_cases edkey : p.key.head? = some 0xed
  · simp [verify,passes,ok.key.ok,edkey,Signed,ed_iff ok.sig.bytes,and_assoc]
  have prefixOK : p.key.head? = some 2 ∨ p.key.head? = some 3 := by
    have good := ok.key.ok
    simp [PaymentPacket.keyOK,edkey] at good
    exact good.2
  simp [verify,passes,ok.key.ok,edkey,Signed,digest,prefixOK,full_iff]

theorem hash_message (p : Packet) :
    List.ofFn (digest p) =
      (SHAHalf.full (TxMap.bytes (PaymentPacket.signingBytes p))).take 32 :=
  SHAHalf.hash_prefix (TxMap.bytes (PaymentPacket.signingBytes p))

theorem result (canon : Mutation.canonical t)
    (sep : HistoryPayment.Apart hash SHAHalf.accountKey parent.seq.val)
    (success : check network (config q prior rules) parent clock t bs = some (ms,b)) :
    ∃ f p x y, Result network (config q prior rules) parent t bs ms b f p x y ∧
      p.src = q.account p.key ∧ Signed q p := by
  obtain ⟨f,p,x,y,ok⟩ := validated canon (by rw [LedgerPayment.account_index]; exact sep) success
  have admitOk := ok.input.packet.admitted
  exact ⟨f,p,x,y,ok,admitOk.2.2.1,(encoding ok.input.packet.valid).mp admitOk.1⟩

theorem secp_values (ok : PaymentPacket.Valid p) (signed : Signed q p)
    (secp : p.key.head? ≠ some 0xed) :
    ∃ r s, p.sig = sequence r s ∧ 0 < be r ∧ be r < groupOrder ∧
      0 < be s ∧ 2 * be s ≤ groupOrder ∧ q.secp p.key (digest p) p.sig = true := by
  rw [Signed,if_neg secp] at signed
  obtain ⟨_,⟨r,s,hit,hr,hs⟩,eq⟩ := signed
  have bounds := numeric_bounds ok.sig.bytes hit
  exact ⟨r,s,(parse_iff.mp hit).2.2,bounds.1.1,hr,bounds.2.1,hs,eq⟩

theorem public_examples : passes RootVector.pub RootVector.sig1 = true ∧
    passes RootVector.pub RootVector.sig2 = true ∧ FlightKey.weak RootVector.pub = false := by
  decide

end XRPL.SignedClose
