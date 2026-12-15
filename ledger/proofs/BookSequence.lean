import Book

/-! Per-key sequence counts on the evolving provisional tree. A repeated
    sender key must spend a fresh sequence, even after a fee-only result. -/
namespace XRPL.BookSequence
open Book
open SHAMap (Key)
open SHAHalf (accountKey)
open LedgerPayment (Config auth)
open Record (Mark)
open Settlement (packet)
open PaySequence (seq Positive)
open TreeUpdate (sameKey)
open RootTotals (counter)
open PayUniverse (accounts)

def address (m : Mark) := accountKey (packet m.receipt).src
def token (m : Mark) := (address m,(packet m.receipt).seq)
def uses (k : Key) (ms : List Mark) := (ms.map fun m => (sameKey k (address m)).toNat).sum
def paid (m : Mark) : Prop := m.receipt = .paid (packet m.receipt) ∧ m.code = 0

variable {n : Nat} {c : Config} {par : Finality.Header} {s u v : State}
  {bs : List Nat} {xs : List (List Nat)} {m : Mark} {ms : List Mark} {k : Key}

theorem marked {f : StoredPolicy.Fees} {p : PaymentPacket.Packet} {x y : RootCodec.Row}
    {b : Seal.Block}
    (res : PayBlock.Result c.rules (auth c) f (tip par s) RootExample.timing s.tree bs p x y
       [] [m] b) :
    packet m.receipt = p ∧ Settlement.fee m.receipt = p.fee := by
  have eq := (List.cons.inj res.transaction.only).1
  rw [eq]
  exact ⟨PayExecute.packet _,PayExecute.charge _⟩

theorem one (h : Step n c par s bs m v) (k : Key) :
    counter v.tree k = counter s.tree k + (sameKey k (address m)).toNat := by
  obtain ⟨_,p,_,_,_,_,_,res,rfl⟩ := h
  have eq := PaySequence.counter res (by simp [PaySequence.Neutral]) k
  rw [LedgerPayment.account_index] at eq
  rw [address,(marked res).1]
  exact eq

theorem used (h : Step n c par s bs m v) :
    counter s.tree (address m) = (packet m.receipt).seq ∧
      (packet m.receipt).seq < counter v.tree (address m) := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  have high := PaySequence.high res
  rw [LedgerPayment.account_index] at high
  rw [address,(marked res).1]
  exact ⟨high.1,high.2.1⟩

theorem preserve (h : Step n c par s bs m v) (pos : Positive s.tree) :
    Positive v.tree ∧ paid m := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  rw [(List.cons.inj (PaySequence.mark res pos).1).1]
  exact ⟨PaySequence.plain_positive res pos,rfl,rfl⟩

theorem steps (tr : Trace n c par s xs ms v) (pos : Positive s.tree) :
    Positive v.tree ∧ ∀ m ∈ ms, paid m := by
  induction tr with
  | nil => exact ⟨pos,by simp⟩
  | cons h _ ih =>
    obtain ⟨safe,label⟩ := preserve h pos
    obtain ⟨endOk,rest⟩ := ih safe
    exact ⟨endOk,by simpa only [List.forall_mem_cons] using And.intro label rest⟩

theorem total (tr : Trace n c par s xs ms v) (k : Key) :
    counter v.tree k = counter s.tree k + uses k ms := by
  induction tr with
  | nil => simp [uses]
  | cons h _ ih =>
    rw [ih,one h]
    simp [uses,Nat.add_assoc]

theorem from_some {a : Nat} (tr : Trace n c par s xs ms v) (pre : seq s.tree k = some a) :
    seq v.tree k = some (a + uses k ms) ∧ a + uses k ms < 2^32 := by
  induction tr generalizing a with
  | nil => simp [uses,pre,PaySequence.bounded pre]
  | @cons s bs m u xs ms v h _ ih =>
    obtain ⟨_,_,_,_,b,_,_,res,rfl⟩ := h
    have eq := (PaySequence.posted res (by simp [PaySequence.Neutral]) pre).1
    rw [LedgerPayment.account_index,← (marked res).1] at eq
    have post : seq (next b).tree k = some (a + (sameKey k (address m)).toNat) := eq
    simpa only [uses,List.map_cons,List.sum_cons,Nat.add_assoc] using ih post

theorem absent (tr : Trace n c par s xs ms v) (k : Key) :
    seq v.tree k = none ↔ seq s.tree k = none := by
  induction tr with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
    exact ih.trans (PaySequence.absent res (by simp [PaySequence.Neutral]) k)

theorem stable (tr : Trace n c par s xs ms v) (can : Mutation.canonical s.tree) :
    accounts v.tree = accounts s.tree := by
  refine StateJournal.strict_ext StateTable.rank _ _
    (StateTable.ascending _) (StateTable.ascending _) ?_
  intro j
  rw [PayUniverse.members can,PayUniverse.members (final can tr)]
  exact not_congr (absent tr j)

theorem limits (tr : Trace n c par s xs ms v) :
    ∀ q ∈ ms, counter s.tree (address q) ≤ (packet q.receipt).seq ∧
      (packet q.receipt).seq < counter v.tree (address q) := by
  induction tr with
  | nil => simp
  | @cons s bs m u xs ms v h tail ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl|later
    · obtain ⟨prior,afterStep⟩ := used h
      refine ⟨Nat.le_of_eq prior,?_⟩
      rw [total tail]
      exact Nat.lt_of_lt_of_le afterStep (Nat.le_add_right ..)
    obtain ⟨first,last⟩ := ih q later
    rw [one h] at first
    exact ⟨Nat.le_trans (Nat.le_add_right ..) first,last⟩

theorem distinct (tr : Trace n c par s xs ms v) : (ms.map token).Nodup := by
  induction tr with
  | nil => exact .nil
  | @cons s bs m u xs ms v h tail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro hit
    obtain ⟨q,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨addr,i⟩ := Prod.mk.inj eq
    have lo := (limits tail q mem).1
    rw [addr,i] at lo
    exact Nat.not_le_of_lt (used h).2 lo

theorem distinct_of_map {α β : Type} (f : α → β) {ys : List α}
    (h : (ys.map f).Nodup) : ys.Nodup := by
  induction ys with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hit => first (List.mem_map.mpr ⟨a,hit,rfl⟩),ih rest⟩

def packetToken (p : PaymentPacket.Packet) := (accountKey p.src,p.seq)

theorem unique_receipts (tr : Trace n c par s xs ms v) :
    (ms.map Mark.receipt).Nodup := by
  apply distinct_of_map (packetToken ∘ packet)
  rw [List.map_map]
  exact distinct tr

theorem unique_packets (tr : Trace n c par s xs ms v) :
    ((ms.map Mark.receipt).map packet).Nodup := by
  apply distinct_of_map packetToken
  rw [List.map_map,List.map_map]
  exact distinct tr

theorem decoded (h : Step n c par s bs m v) :
    PaymentPacket.decode bs = some (packet m.receipt) := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  rw [res.admission.wire,PaymentPacket.decode_encode res.admission.valid,(marked res).1]

theorem from_wire (tr : Trace n c par s xs ms v) (hit : bs ∈ xs) :
    ∃ m ∈ ms, PaymentPacket.decode bs = some (packet m.receipt) := by
  induction tr with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨_,List.mem_cons_self,decoded h⟩
    obtain ⟨q,mem,eq⟩ := ih later
    exact ⟨q,List.mem_cons_of_mem _ mem,eq⟩

theorem unique_bytes (tr : Trace n c par s xs ms v) : xs.Nodup := by
  induction tr with
  | nil => exact .nil
  | cons h tail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro hit
    obtain ⟨q,mem,eq⟩ := from_wire tail hit
    have same := Option.some.inj (eq.symm.trans (decoded h))
    exact (List.nodup_cons.mp (distinct (.cons h tail))).1
      (List.mem_map.mpr ⟨q,mem,congrArg packetToken same⟩)

theorem no_replay (tr : Trace n c par s xs ms v) (hit : bs ∈ xs) (cfg : Config)
    (f : StoredPolicy.Fees) (parent : Finality.Header) :
    StoredPayment.check (auth cfg) f parent v.tree bs = none := by
  cases eq : StoredPayment.check (auth cfg) f parent v.tree bs with
  | none => rfl
  | some data =>
    obtain ⟨q,a,b⟩ := data
    have post := StoredPayment.check_iff.mp eq
    obtain ⟨j,mem,wire⟩ := from_wire tr hit
    rw [post.wire,PaymentPacket.decode_encode post.valid] at wire
    have lt := (limits tr j mem).2
    have src := post.src
    rw [LedgerPayment.account_index] at src
    rw [address,← Option.some.inj wire,RootTotals.counter,RootTotals.decoded,src] at lt
    exfalso
    exact Nat.lt_irrefl _ (show q.seq < q.seq by
      have same := post.admitted.2.2.2.1
      rw [same] at lt ⊢
      exact lt)

end XRPL.BookSequence
