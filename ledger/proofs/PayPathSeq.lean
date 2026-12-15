import PayPath
import PaySequence

/-! Sequence and occurrence accounting for entire one-payment histories. -/
namespace XRPL.PayPathSeq
open SHAMap PayPath
open TreeUpdate (sameKey)
open RootTotals (counter)
open PaySequence (Positive seq)
open SHAHalf (accountKey)

def address (d : Child) := accountKey d.packet.src
def token (d : Child) := (address d,d.packet.seq)
def uses (k : Key) (ds : List Child) := (ds.map fun d => (sameKey k (address d)).toNat).sum
def paid (d : Child) : Prop :=
  ∃ nodes, d.marks = [⟨.paid d.packet,0,nodes⟩]

variable {sys : System} {s v : State} {i : Input} {d : Child}
  {is : List Input} {ds : List Child} {k : Key} {n : Nat}

theorem one (h : Step sys s i d) (k : Key) :
    counter (after d).tree k = counter s.tree k + (sameKey k (address d)).toNat := by
  obtain ⟨_,_,_,_,_,loaded,_,_,res⟩ := h.read
  have eq := PaySequence.counter res (PaySequence.neutral res loaded) k
  rw [LedgerPayment.account_index] at eq
  exact eq

theorem used (h : Step sys s i d) :
    counter s.tree (address d) = d.packet.seq ∧
      d.packet.seq < counter (after d).tree (address d) := by
  obtain ⟨_,_,_,_,_,_,_,_,res⟩ := h.read
  have high := PaySequence.high res
  rw [LedgerPayment.account_index] at high
  exact ⟨high.1,high.2.1⟩

theorem preserve (h : Step sys s i d) (pos : Positive s.tree) :
    Positive (after d).tree ∧ paid d := by
  obtain ⟨_,_,_,_,_,loaded,_,_,res⟩ := h.read
  exact ⟨PaySequence.preserve res loaded pos,_,(PaySequence.mark res pos).1⟩

theorem steps (tr : Trace sys s is ds v) (pos : Positive s.tree) :
    Positive v.tree ∧ ∀ d ∈ ds, paid d := by
  induction tr with
  | nil => exact ⟨pos,by simp⟩
  | cons h _ ih =>
    obtain ⟨safe,label⟩ := preserve h pos
    obtain ⟨endOk,rest⟩ := ih safe
    exact ⟨endOk,by simpa only [List.forall_mem_cons] using And.intro label rest⟩

theorem total (tr : Trace sys s is ds v) (k : Key) :
    counter v.tree k = counter s.tree k + uses k ds := by
  induction tr with
  | nil => simp [uses]
  | cons h _ ih =>
    rw [ih,one h]
    simp [uses,Nat.add_assoc]

theorem from_some (tr : Trace sys s is ds v) (pre : seq s.tree k = some n) :
    seq v.tree k = some (n + uses k ds) ∧ n + uses k ds < 2^32 := by
  induction tr generalizing n with
  | nil => simp [uses,pre,PaySequence.bounded pre]
  | @cons s i d is ds v h _ ih =>
    obtain ⟨_,_,_,_,_,loaded,_,_,res⟩ := h.read
    have eq := (PaySequence.posted res (PaySequence.neutral res loaded) pre).1
    rw [LedgerPayment.account_index] at eq
    have post : seq (after d).tree k = some (n + (sameKey k (address d)).toNat) :=
      eq
    simpa only [uses,List.map_cons,List.sum_cons,Nat.add_assoc] using ih post

theorem absent (tr : Trace sys s is ds v) (k : Key) :
    seq v.tree k = none ↔ seq s.tree k = none := by
  induction tr with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_,_,_,_,_,loaded,_,_,res⟩ := h.read
    exact ih.trans (PaySequence.absent res (PaySequence.neutral res loaded) k)

theorem limits (tr : Trace sys s is ds v) :
    ∀ d ∈ ds, counter s.tree (address d) ≤ d.packet.seq ∧
      d.packet.seq < counter v.tree (address d) := by
  induction tr with
  | nil => simp
  | @cons s i d is ds v h tail ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl|later
    · obtain ⟨prior,afterStep⟩ := used h
      refine ⟨Nat.le_of_eq prior,?_⟩
      rw [total tail]
      exact Nat.lt_of_lt_of_le afterStep (Nat.le_add_right ..)
    obtain ⟨first,last⟩ := ih e later
    rw [one h] at first
    exact ⟨Nat.le_trans (Nat.le_add_right ..) first,last⟩

theorem distinct (tr : Trace sys s is ds v) : (ds.map token).Nodup := by
  induction tr with
  | nil => exact .nil
  | @cons s i d is ds v h tail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro hit
    obtain ⟨q,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨addr,n⟩ := Prod.mk.inj eq
    have lo := (limits tail q mem).1
    rw [addr,n] at lo
    exact Nat.not_le_of_lt (used h).2 lo

theorem valid (tr : Trace sys s is ds v) :
    ∀ d ∈ ds, PaymentPacket.Valid d.packet ∧ d.packet.src = sys.crypto.account d.packet.key ∧
      SignedClose.Signed sys.crypto d.packet := by
  induction tr with
  | nil => simp
  | cons h _ ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨(signed h).1,(signed h).2.2⟩
    exact ih q later

theorem unique_bytes (tr : Trace sys s is ds v) : (is.map Input.bytes).Nodup := by
  rw [wires tr]
  induction tr with
  | nil => exact .nil
  | @cons s i d is ds v h tail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro hit
    obtain ⟨q,mem,eq⟩ := List.mem_map.mp hit
    have same := PaymentPacket.encode_injective (valid tail q mem).1 (signed h).1 eq
    have clash : token q = token d := by unfold token address; rw [same]
    have nd := distinct (.cons h tail)
    exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨q,mem,clash⟩)

end XRPL.PayPathSeq
