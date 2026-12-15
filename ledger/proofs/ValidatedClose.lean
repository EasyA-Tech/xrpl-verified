import Validation
import FlightKey
import FlightValidity

/-! Account writes, transaction inclusion and the generated adapter terms
    have the same packet witness. The ELF comparison is external. -/
namespace XRPL.ValidatedClose
open SHAMap PaymentTerms PaymentWord Validation
open LedgerPayment (Config Ready auth)
open SHAHalf (hash)
open PaymentPacket (Packet)
open RootCodec (Row)
open StoredPolicy (Fees)
open AmendmentTable

def profile (network : Nat) : Network := ⟨network,FlightKey.weak⟩

def check (network : Nat) (c : Config) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) := build (profile network) c parent clock t bs

def firstCheck (c : Config) (p : Packet) :=
  FlightValidity.check (CommonFlight.paymentTx p (zero p))
    {cleanup34 := Activation.enabled c.rules fixCleanup3_4_0.id,
     signatureOK := c.verify p.key p.sig (PaymentPacket.signingBytes p), localOK := true}

def Eligible (network : Nat) (c : Config) (p : Packet) :=
  network ≤ 1024 ∧ TxMap.txID hash (.paid p) ≠ zeroDigest ∧
    (cleanup c = true → p.key.head? = some 0xed →
      p.key ∉ FlightKey.points ∧ FlightKey.Reduced p.key)

variable {network : Nat} {c : Config} {p : Packet} {f : Fees} {t : Tree}
  {x y : Row} {parent : Finality.Header} {clock : Seal.Timing} {bs : List Nat}
  {ms : List Record.Mark} {b : Seal.Block}

theorem cache_empty (c : Config) (p : Packet) : firstCheck c p = fresh c p := by
  cases h : c.verify p.key p.sig (PaymentPacket.signingBytes p) <;>
    simp [firstCheck,FlightValidity.check,FlightValidity.evaluate,FlightValidity.localCheck,
      FlightValidity.project,FlightValidity.writeSig,FlightValidity.old,FlightValidity.cached,
      CommonFlight.paymentTx,CommonFlight.inner,fresh,h]

theorem eligible_iff (v : PaymentPacket.Valid p) :
    remaining (profile network) c p ↔ Eligible network c p := by
  simp only [profile,remaining,Eligible,FlightKey.acceptable v.key.bytes v.key.ok]

theorem refinement :
    check network c parent clock t bs = some (ms,b) ↔
    HistoryPayment.build c parent clock t bs = some (ms,b) ∧
      ∃ p, PaymentPacket.Valid p ∧ bs = PaymentPacket.encode p ∧ Eligible network c p := by
  rw [check,build_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro p
  rw [LocalPayment.checked_iff]
  constructor
  · rintro ⟨⟨v,w⟩,elig⟩
    exact ⟨v,w,(eligible_iff v).mp elig⟩
  rintro ⟨v,w,elig⟩
  exact ⟨⟨v,w⟩,(eligible_iff v).mpr elig⟩

theorem wrong_network (bad : 1024 < network) (c : Config) (parent : Finality.Header)
    (clock : Seal.Timing) (t : Tree) (bs : List Nat) :
    check network c parent clock t bs = none := by
  cases h : check network c parent clock t bs with
  | none => rfl
  | some output =>
    obtain ⟨ms,b⟩ := output
    obtain ⟨_,_,_,_,le,_⟩ := refinement.mp h
    omega

structure Result (network : Nat) (c : Config) (parent : Finality.Header) (t : Tree)
    (bs : List Nat) (ms : List Record.Mark) (b : Seal.Block)
    (f : Fees) (p : Packet) (x y : Row) : Prop where
  input : Ready c parent t bs f p x y
  eligible : Eligible network c p
  validity : firstCheck c p = .valid
  stagesOK : ∃ s, fees c t = some s ∧ FeeSettings.policyFees s = some f ∧
    stages (profile network) c s f p (some x) (some y) = 0
  featuresOK : features (observe c.rules p f (some y)) = 1
  mask : flag_mask (observe c.rules p f (some y)) =
    (Activation.paymentMask c.rules false).zeroExtend 64
  paymentFlight : flight (observe c.rules p f (some y)) 0 0 = 0
  paymentClaim : claim (observe c.rules p f (some y)) 0 0 0 0 0 0 = 0
  singleSign : single (signing (auth c) p x) = 0
  depositAuth : NativeResult.need f p y = true → deposit (access t p y) 0 0 = 0
  nativeResults : NativeResult.Agrees t f p x y (TxMap.txID hash (.paid p)) b.header.seq.val
  linked : Finality.linked hash b.header [parent]
  burned : (b.header.drops.val : Int) + p.fee = (parent.drops.val : Int)
  stored : PaymentResult.Effect (StoredPayment.derived (auth c) f t) hash b.header.seq.val
    p x y b.state.tree ms
  committed : ∃ body, Metadata.decode (Record.labels ms (.paid p)) = some (0,0,body) ∧
    (Record.labels ms (.paid p)).length ≤ 291 ∧
    verifyProofPath (TxMap.txHash hash) (TxMap.txID hash (.paid p)) b.header.txs
      (AccountJournal.proofFor (TxMap.txHash hash) b.tx (TxMap.txID hash (.paid p))) =
      some (TxMap.payload (Record.labels ms) (.paid p))

theorem validated (canon : Mutation.canonical t)
    (sep : HistoryPayment.Apart hash (auth c).index parent.seq.val)
    (success : check network c parent clock t bs = some (ms,b)) :
    ∃ f p x y, Result network c parent t bs ms b f p x y := by
  obtain ⟨old,q,checked,extra⟩ := build_iff.mp success
  obtain ⟨f,p,x,y,ready,decoded,_,link,burn,writes,commit⟩ := PaymentResult.summary canon sep old
  cases Option.some.inj (checked.symm.trans decoded)
  have v := ready.packet.valid
  obtain ⟨s,fee,policyFee⟩ := fee_iff.mp ready.fee
  obtain ⟨sig,enabled,signer,seq,_,tag,approve,_,balance⟩ := ready.packet.admitted
  have enough : q.fee ≤ x.balance := by
    have amount : 0 < q.amount := v.amount.1
    omega
  have sigOK : c.verify q.key q.sig (PaymentPacket.signingBytes q) = true := sig
  obtain ⟨feature,mask⟩ := extras c.rules q f (some y)
  refine ⟨f,q,x,y,ready,(eligible_iff v).mp extra,?_,⟨s,fee,policyFee,?_⟩,feature,?_,
    flight_result v ..,?_,single_success.mpr ⟨enabled,signer⟩,?_,NativeResult.accepted ready.packet ..,
    link,burn,writes,commit⟩
  · simp [cache_empty,fresh,sigOK]
  · exact (stages_iff v (RootView.read_iff.mp ready.packet.src).1).mpr
      ⟨extra,sigOK,seq,enabled,signer,enough,tag⟩
  · rw [mask,(Activation.payment_masks c.rules).1]
    rfl
  · rw [claim_result]
    simp [tag]
  intro need
  apply (authorization v).mpr
  rcases approve with ⟨l,r⟩|pass
  · simp [NativeResult.need,Int.not_lt.mpr l,Int.not_lt.mpr r] at need
  exact pass

end XRPL.ValidatedClose
