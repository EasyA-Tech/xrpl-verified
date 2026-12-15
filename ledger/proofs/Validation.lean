import NativeResult
import CommonFlight
import CommonClaim
import PaymentResult

/-! Independent selector for the first, ordinary direct XRP payment on
    a closed view with a fixed rules snapshot and a fresh validity check. -/
namespace XRPL.Validation
open SHAMap PaymentTerms PaymentWord AmendmentTable
open LedgerPayment (Config Ready modern smart auth)
open SHAHalf (hash)
open PaymentPacket (Packet)
open RootCodec (Row)
open StoredPolicy (Fees)
open FeeSettings (Schedule)
open CommonFlight (Validity)

structure Network where
  network : Nat
  weak : List Nat → Bool

def fees (c : Config) (t : Tree) : Option Schedule :=
  match TreeUpdate.get t (FeeSettings.key hash) with
  | none => some c.prior
  | some bs => do
    let value ← FeeSettings.decode bs
    FeeSettings.setup (modern c) (smart c) c.prior (some (FeeSettings.fields value))

def zero (p : Packet) := TreeUpdate.sameKey (TxMap.txID hash (.paid p)) zeroDigest
def cleanup (c : Config) := Activation.enabled c.rules fixCleanup3_5_0.id

def fresh (c : Config) (p : Packet) : Validity :=
  if c.verify p.key p.sig (PaymentPacket.signingBytes p) then .valid else .sigBad

def flightCode (n : Network) (c : Config) (p : Packet) (f : Fees) (y : Option Row) : Int :=
  let w := observe c.rules p f y
  let ctx := CommonFlight.paymentCtx n.network (Activation.enabled c.rules fixCleanup3_2_0.id)
    (cleanup c) n.weak (fresh c p)
  CommonFlight.invoke {ctx with mask := (flag_mask w).toNat, extraFeatures := features w == 1}
    (CommonFlight.paymentTx p (zero p)) (flight w 0 0).toInt

/-- The fee and sequence code reads only the signer field of Policy.
    Give all unrelated methods executable values. -/
def policy (c : Config) : Pipeline.Policy where
  key := SHAHalf.accountKey
  pack := fun _ _ => []
  unpack := fun _ _ => none
  signer := c.signer
  verify := c.verify
  root := fun _ _ => ⟨false,none⟩
  reserve := fun _ _ => 0
  base := fun _ => 0
  needsTag := fun _ _ => false
  pseudo := fun _ _ => false
  restricted := fun _ _ => false
  approved := fun _ _ _ => false

/-- The first transaction is checked against an empty local transaction set. -/
def stages (n : Network) (c : Config) (s : Schedule) (f : Fees)
    (p : Packet) (x y : Option Row) : Int :=
  CommonFlight.first [flightCode n c p f y,
    CommonClaim.direct (policy c) s p x false,
    (claim (observe c.rules p f y) 0 0 0 0 0 0).toInt]

def remaining (n : Network) (c : Config) (p : Packet) : Prop :=
  n.network ≤ 1024 ∧ TxMap.txID hash (.paid p) ≠ zeroDigest ∧
    (cleanup c = true → n.weak p.key = false)

def select (n : Network) (c : Config) (parent : Finality.Header) (t : Tree)
    (bs : List Nat) : Option (Fees × Packet × Row × Row) := do
  let p ← LocalPayment.checked bs
  let s ← fees c t
  let f ← FeeSettings.policyFees s
  let x ← TreeUpdate.getRow t ((auth c).index p.src)
  let y ← TreeUpdate.getRow t ((auth c).index p.dst)
  if LedgerPayment.matchesRoot parent t && StoredPayment.bounds parent p x y &&
      DepositEntry.consistent hash t p.src p.dst &&
      (stages n c s f p (some x) (some y) == 0) && decide (p.seq + 1 < 2^32) &&
      StoredPayment.deposit f t p y &&
      decide (p.amount + max (StoredPolicy.reserve f x) p.fee ≤ x.balance)
  then some (f,p,x,y) else none

def build (n : Network) (c : Config) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (old,hist) ← HistoryPayment.load hash t parent.seq.val
  let (_,p,_,_) ← select n c parent t bs
  SkipClose.build parent clock t [.paid p] (fun _ => 0) old hist

variable {n : Network} {c : Config} {p : Packet} {f : Fees} {t : Tree} {s : Schedule}
  {x y : Row} {parent : Finality.Header} {clock : Seal.Timing} {bs : List Nat}
  {ms : List Record.Mark} {b : Seal.Block}

theorem schedule (c : Config) (t : Tree) :
    (fees c t).bind FeeSettings.policyFees =
    FeeSettings.read hash t (modern c) (smart c) c.prior := by
  rw [fees,TreeUpdate.get_eq,FeeSettings.read]
  cases lookup (FeeSettings.key hash) 0 t with
  | none => rfl
  | some data => cases eq : FeeSettings.decode data <;> simp [FeeSettings.extract,eq]

theorem fee_iff :
    FeeSettings.read hash t (modern c) (smart c) c.prior = some f ↔
    ∃ s, fees c t = some s ∧ FeeSettings.policyFees s = some f := by
  rw [← schedule,Option.bind_eq_some]

theorem zero_iff : zero p = false ↔ TxMap.txID hash (.paid p) ≠ zeroDigest := by
  rw [zero,Bool.eq_false_iff,Ne,TreeUpdate.sameKey_iff]

theorem flight_iff (v : PaymentPacket.Valid p) (dst : Option Row) :
    flightCode n c p f dst = 0 ↔ remaining n c p ∧
    c.verify p.key p.sig (PaymentPacket.signingBytes p) = true := by
  obtain ⟨feat,mask⟩ := extras c.rules p f dst
  unfold flightCode
  dsimp only
  rw [feat,mask,flight_result v]
  change CommonFlight.invoke
    (CommonFlight.paymentCtx n.network (Activation.enabled c.rules fixCleanup3_2_0.id)
      (cleanup c) n.weak (fresh c p)) (CommonFlight.paymentTx p (zero p)) 0 = 0 ↔ _
  rw [CommonFlight.invoke_payment_iff v,zero_iff]
  simp [fresh,remaining,and_assoc]

theorem stages_iff (v : PaymentPacket.Valid p) (vx : RootCodec.Valid x) :
    stages n c s f p (some x) (some y) = 0 ↔ remaining n c p ∧
      c.verify p.key p.sig (PaymentPacket.signingBytes p) = true ∧
      p.seq = x.sequence ∧ StoredPolicy.disabled x = false ∧ p.src = c.signer p.key ∧
      p.fee ≤ x.balance ∧ StoredPolicy.tagRequired y = false := by
  simp only [stages,CommonFlight.first_cons,flight_iff v,CommonClaim.direct_success v vx,claim_result]
  cases StoredPolicy.tagRequired y <;> simp [policy,CommonFlight.first,and_assoc]

theorem select_iff :
    select n c parent t bs = some (f,p,x,y) ↔ Ready c parent t bs f p x y ∧ remaining n c p := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some,StoredPayment.row]
  constructor
  · rintro ⟨q,parsed,a,hf,g,pf,u,source,v,dest,hit⟩
    split at hit
    · rename_i valid
      cases hit
      obtain ⟨packet,wire⟩ := (LocalPayment.checked_iff ..).mp parsed
      simp only [Bool.and_eq_true,LedgerPayment.matchesRoot_iff,StoredPayment.bounds_iff,
        DepositEntry.consistent_iff,beq_iff_eq,decide_eq_true_eq,StoredPayment.deposit_iff,
        StoredPolicy.funded,stages_iff packet (RootView.read_iff.mp source).1] at valid
      obtain ⟨⟨⟨⟨⟨⟨digest,limits⟩,typed⟩,⟨extra,sig,seq,enabled,signer,_,tag⟩⟩,fits⟩,access⟩,funds⟩ := valid
      exact ⟨⟨digest,fee_iff.mpr ⟨_,hf,pf⟩,⟨packet,wire,source,dest,limits,
        sig,enabled,signer,seq,fits,tag,access,funds⟩,typed⟩,extra⟩
    contradiction
  rintro ⟨r,extra⟩
  obtain ⟨sched,hf,pf⟩ := fee_iff.mp r.fee
  have v := r.packet.valid
  have vx := (RootView.read_iff.mp r.packet.src).1
  obtain ⟨sig,enabled,signer,seq,fits,tag,approval,finances⟩ := r.packet.admitted
  have funds : p.fee ≤ x.balance := by
    have pos : 0 < p.amount := v.amount.1
    have bound := finances.2
    omega
  have passed : stages n c sched f p (some x) (some y) = 0 :=
    (stages_iff v vx).mpr ⟨extra,sig,seq,enabled,signer,funds,tag⟩
  refine ⟨p,(LocalPayment.checked_iff ..).mpr ⟨v,r.packet.wire⟩,sched,hf,f,pf,x,
    r.packet.src,y,r.packet.dst,?_⟩
  simp [LedgerPayment.matchesRoot_iff.mpr r.digest,StoredPayment.bounds_iff.mpr r.packet.limits,
    DepositEntry.consistent_iff.mpr r.typed,passed,fits,StoredPayment.deposit_iff.mpr approval,
    (StoredPolicy.funded ..).mpr finances]

theorem build_iff :
    build n c parent clock t bs = some (ms,b) ↔
    HistoryPayment.build c parent clock t bs = some (ms,b) ∧
    ∃ p, LocalPayment.checked bs = some p ∧ remaining n c p := by
  simp only [build,HistoryPayment.build,LedgerPayment.history,Option.bind_eq_bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨old,hist⟩,hit,⟨f,p,x,y⟩,good,run⟩
    obtain ⟨ready,extra⟩ := select_iff.mp good
    exact ⟨⟨_,hit,_,LedgerPayment.prepare_iff.mpr ready,run⟩,
      p,(LocalPayment.checked_iff ..).mpr ⟨ready.packet.valid,ready.packet.wire⟩,extra⟩
  rintro ⟨⟨⟨old,hist⟩,hit,⟨f,p,x,y⟩,good,run⟩,q,decoded,extra⟩
  have ready := LedgerPayment.prepare_iff.mp good
  have eq := (LocalPayment.checked_iff ..).mpr ⟨ready.packet.valid,ready.packet.wire⟩
  cases Option.some.inj (decoded.symm.trans eq)
  exact ⟨_,hit,_,select_iff.mpr ⟨ready,extra⟩,run⟩

end XRPL.Validation
