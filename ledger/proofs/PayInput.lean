import PayChecks
import PayCommit
import PaymentResult

/-! A payment whose two ordinary AccountRoot rows are read at their
    addressed storage keys. No key-injectivity assumption for these reads. -/
namespace XRPL.PayInput
open SHAMap (Key)
open StoredPayment (Crypto)
open StoredPolicy (Fees)
open RootCodec (Row)
open PaymentPacket (Packet)
open StateTable (Base)
open Accounting (cap)
open RootEffects (send credit debit)

structure Case where
  base : Base
  rules : Activation.Rules
  height : Nat
  src : Key
  dst : Key
  a : Row
  b : Row
  p : Packet

def context (c : Case) : InvariantView.Context :=
  ⟨c.base,0,c.rules,c.p.fee⟩

structure Ready (c : Case) : Prop where
  width : c.height < 2^32
  source : c.base c.src = some (.account c.a.balance)
  dest : c.base c.dst = some (.account c.b.balance)
  distinct : c.src ≠ c.dst
  oldA : RootCodec.Valid c.a
  oldB : RootCodec.Valid c.b
  sender : c.a.address = c.p.src
  receiver : c.b.address = c.p.dst
  before : c.a.sequence = c.p.seq
  next : c.p.seq + 1 < 2^32
  amount : 0 < c.p.amount
  cost : 0 ≤ c.p.fee
  funds : c.p.amount + c.p.fee ≤ c.a.balance
  total : c.a.balance + c.b.balance ≤ cap

def baseAt (other : Base) (t : SHAMap.Tree) : Base := fun k =>
  match TreeUpdate.getRow t k with
  | some a => some (.account a.balance)
  | none => other k

def load (other : Base) (rules : Activation.Rules) (e : Crypto)
    (parent : Finality.Header) (t : SHAMap.Tree) (p : Packet) (a b : Row) : Case :=
  ⟨baseAt other t,rules,parent.seq.val+1,e.index p.src,e.index p.dst,a,b,p⟩

variable {e : Crypto} {parent : Finality.Header} {t : SHAMap.Tree} {p : Packet} {a b : Row}
    {bs : List Nat} {f : Fees} {k : Key} {c : Case}

theorem reading (other : Base) (h : RootView.read t k = some a) :
    baseAt other t k = some (.account a.balance) := by
  simp [baseAt,StoredPayment.row,h]

theorem distinct (h : StoredPayment.Accepted e f parent t bs p a b) :
    e.index p.src ≠ e.index p.dst := StoredPayment.apart h

theorem accepted (other : Base) (r : Activation.Rules)
    (h : StoredPayment.Accepted e f parent t bs p a b) : Ready (load other r e parent t p a b) := by
  obtain ⟨_,_,_,seq,fit,_,_,_,funded⟩ := h.admitted
  exact ⟨h.limits.width,reading _ h.src,reading _ h.dst,distinct h,
    (RootView.read_iff.mp h.src).1,(RootView.read_iff.mp h.dst).1,h.limits.source,h.limits.dest,
    seq.symm,fit,h.valid.amount.1,h.valid.fee.1,funded,Int.le_trans h.limits.total h.limits.cap⟩

theorem checked (other : Base) (r : Activation.Rules)
    (h : StoredPayment.check e f parent t bs = some (p,a,b)) :
    Ready (load other r e parent t p a b) := accepted other r (StoredPayment.check_iff.mp h)

theorem fee (h : Ready c) : 0 ≤ c.p.fee ∧ c.p.fee < cap := by
  have := h.amount
  have := h.funds
  have := h.oldA.balance
  refine ⟨h.cost,?_⟩; unfold cap; omega

theorem funded (h : Ready c) :
    c.p.fee ≤ c.a.balance ∧ min c.p.fee c.a.balance = c.p.fee := by
  have := h.amount; have := h.funds; omega

theorem bounds (h : Ready c) :
    0 ≤ c.a.balance - c.p.fee - c.p.amount ∧
    c.b.balance + c.p.amount ≤ cap ∧
    (c.a.balance - c.p.fee - c.p.amount) + (c.b.balance + c.p.amount) + c.p.fee =
      c.a.balance + c.b.balance := by
  have := h.funds; have := h.cost; have := h.total; omega

theorem writes (h : Ready c) :
    RootCodec.Valid (send c.a c.p) ∧ RootCodec.Valid (credit c.b c.p) ∧
    RootCodec.Valid (debit c.a c.p c.p.fee) := by
  have a := h.oldA
  have b := h.oldB
  have cost := h.cost; have amount := h.amount
  have al := a.balance; have bl := b.balance; have bound := bounds h
  have fit := (funded h).1
  unfold cap at bound
  refine ⟨⟨a.address,a.flags,h.next,a.owners,?_,a.previousLedger⟩,
    ⟨b.address,Nat.lt_of_le_of_lt Nat.and_le_left b.flags,b.sequence,b.owners,?_,b.previousLedger⟩,
    ⟨a.address,a.flags,h.next,a.owners,?_,a.previousLedger⟩⟩ <;>
    simp only [send,credit,debit] <;> omega

def payer (c : Case) : ResetSafety.Input :=
  ⟨c.p.src,none,none,true,true,some c.a.balance,none,0,.seq c.p.seq,
    ⟨false,false,false,false,false,⟨none,.empty,0,false⟩,false,false⟩⟩

theorem reset (h : Ready c) : ResetSafety.reset (payer c) c.p.fee =
    ⟨0,c.p.fee,some (some (c.a.balance-c.p.fee))⟩ := by
  have charge : ResetSafety.charge (payer c) c.p.fee = c.p.fee := by
    change (if c.p.fee > c.a.balance then c.a.balance else c.p.fee) = c.p.fee
    rw [if_neg (Int.not_lt.mpr (funded h).1)]
  change ResetSafety.Returned.mk 0 (ResetSafety.charge (payer c) c.p.fee)
    (some (ResetSafety.field (payer c)
      (c.a.balance - ResetSafety.charge (payer c) c.p.fee))) = _
  rw [charge]
  simp [ResetSafety.field,payer,ResetSafety.isPool,ResetSafety.payer,CommonStages.getFeePayer]

end XRPL.PayInput
