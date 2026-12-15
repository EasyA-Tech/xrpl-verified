import ApplyPaymentNative
import PayInput

/-! Existing ordinary AccountRoot rows and a successfully decoded, charged,
    explicit XRP payment. No aliasing of source and destination in this profile. -/
namespace XRPL.ApplyPaymentStored
open ApplyPayment
open ApplyPaymentNative (Permission Funded CanPay)
open Activation (Rules)
open RootCodec (Row)
open StoredPolicy (Fees)
open RootEffects (debit send credit)
open StoredPayment (Crypto Accepted)
open SHAMap (Tree)

def packet (p : PaymentPacket.Packet) : Packet :=
  {account := p.src, destination := p.dst, amount := ⟨.issue 0 0,p.amount.toNat,false,0⟩,
   fee := p.fee, payer := p.src}

def root (a : Row) : Account :=
  {balance := a.balance, sequence := a.sequence, spent := a.flags.testBit 16}

def permission (t : Tree) (p : PaymentPacket.Packet) (b : Row) : Int :=
  if !StoredPolicy.restricted b ||
      (TreeUpdate.get t (StoredPolicy.preauthKey SHAHalf.hash p.src p.dst)).isSome then 0 else 139

def facts (fees : Fees) (t : Tree) (p : PaymentPacket.Packet) (a b : Row) : Facts :=
  {src := some (root (debit a p p.fee)), dst := some (root b), preFee := a.balance,
   reserve := StoredPolicy.reserve fees a, base := fees.baseReserve, preauth := permission t p b}

def run (r : Rules) (fees : Fees) (t : Tree) (p : PaymentPacket.Packet) (a b : Row) :=
  let f := facts fees t p a b
  direct (packet p) f (prepare r (packet p) f)

variable {r : Rules} {fees : Fees} {p : PaymentPacket.Packet} {a b : Row} {t : Tree}
    {e : Crypto} {parent : Finality.Header} {bs : List Nat}

theorem init (r : Rules) (fees : Fees) (t : Tree) (p : PaymentPacket.Packet) (a b : Row) :
    prepare r (packet p) (facts fees t p a b) =
    ⟨0,some (root (debit a p p.fee)),some (root b),[],false,false,true,.native⟩ := rfl

theorem value (pos : 0 ≤ p.amount) : drops (packet p) = p.amount := by
  simp [drops,packet,Int.toNat_of_nonneg pos]

theorem approval : permission t p b = 0 ↔ StoredPolicy.restricted b = false ∨
    ∃ data, SHAMap.lookup (StoredPolicy.preauthKey SHAHalf.hash p.src p.dst) 0 t = some data := by
  cases h : StoredPolicy.restricted b <;> simp [permission,h,TreeUpdate.get_eq,Option.isSome_iff_exists,CommonStages.ite_eq_iff]

theorem access (pos : 0 ≤ p.amount) :
    Permission (packet p) (facts fees t p a b) (root b) ↔
    StoredPolicy.deposit fees SHAHalf.hash t p b := by
  rw [Permission,value pos]
  simp only [facts,root,approval,StoredPolicy.deposit]

theorem funds (pos : 0 ≤ p.amount) :
    Funded (packet p) (facts fees t p a b) ↔
    p.amount + StoredPolicy.reserve fees a ≤ a.balance ∧ p.amount + p.fee ≤ a.balance := by
  rw [ApplyPaymentNative.funded,value pos]
  simp [packet,facts]

theorem equivalent (pos : 0 ≤ p.amount) :
    (run r fees t p a b).code = 0 ↔
    (p.amount + StoredPolicy.reserve fees a ≤ a.balance ∧ p.amount + p.fee ≤ a.balance) ∧
      StoredPolicy.deposit fees SHAHalf.hash t p b := by
  change (transfer (packet p) (facts fees t p a b) (root (debit a p p.fee)) (root b)).code = 0 ↔ _
  rw [ApplyPaymentNative.success,CanPay,funds pos,access pos]
  exact and_congr_right fun _ => and_iff_right rfl

theorem accept (ok : Accepted e fees parent t bs p a b) :
    (run r fees t p a b).code = 0 := by
  obtain ⟨_,_,_,_,_,_,auth,paid⟩ := ok.admitted
  exact (equivalent (Int.le_of_lt ok.valid.amount.1)).mpr ⟨paid,auth⟩

theorem effects (pos : 0 ≤ p.amount) (ok : (run r fees t p a b).code = 0) :
    run r fees t p a b =
      ⟨0,some (root (send a p)),some (root (credit b p)),
        ApplyPayment.guard (packet p) (facts fees t p a b) (root b)⟩ := by
  have src : ApplyPaymentNative.send (packet p) (root (debit a p p.fee)) = root (send a p) := by
    rw [ApplyPaymentNative.send,value pos]
    rfl
  have dst : ApplyPaymentNative.receive (packet p) (root b) = root (credit b p) := by
    rw [ApplyPaymentNative.receive,value pos]
    simp [root,credit,RootEffects.clear_bits _ 16 (by decide)]
  change (transfer (packet p) (facts fees t p a b) (root (debit a p p.fee)) (root b)).code = 0 at ok
  rw [← src,← dst]
  exact ApplyPaymentNative.paid (ApplyPaymentNative.success.mp ok)

theorem decoded (r : Rules) (ok : StoredPayment.check e fees parent t bs = some (p,a,b)) :
    PaymentPacket.decode bs = some p ∧ e.index p.src ≠ e.index p.dst ∧
    (run r fees t p a b).code = 0 ∧ (run r fees t p a b).src = some (root (send a p)) ∧
    (run r fees t p a b).dst = some (root (credit b p)) ∧
    RootCodec.Valid (send a p) ∧ RootCodec.Valid (credit b p) ∧
    (send a p).balance + (credit b p).balance + p.fee = a.balance + b.balance := by
  have h := StoredPayment.check_iff.mp ok
  have pass := accept (r:=r) h
  have read : PaymentPacket.decode bs = some p := by
    rw [h.wire,PaymentPacket.decode_encode h.valid]
  have ready := PayInput.accepted (fun _ => none) r h
  have writes := PayInput.writes ready
  refine ⟨read,PayInput.distinct h,pass,?_,?_,writes.1,writes.2.1,(PayInput.bounds ready).2.2⟩ <;>
    rw [effects (Int.le_of_lt h.valid.amount.1) pass]

end XRPL.ApplyPaymentStored
