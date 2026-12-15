import BookSupply

/-! Reconcile any group of keys, recording the actual amount paid on each
    receipt. Transfers crossing the group boundary remain visible. -/
namespace XRPL.BookBalance
open Book
open BookSequence (address)
open Record (Mark)
open LedgerPayment (Config auth)
open SHAHalf (accountKey)
open SHAMap (Key Tree lookup)
open RootTotals (drops total)
open Settlement (packet fee posting)
open scoped Classical
noncomputable section

def recipient (m : Mark) := accountKey (packet m.receipt).dst
def value (m : Mark) := (posting m.receipt).amount

def delta (k : Key) (m : Mark) :=
  (if k = recipient m then value m else 0) -
  (if k = address m then value m + fee m.receipt else 0)

def net (ks : List Key) (m : Mark) :=
  (if recipient m ∈ ks then value m else 0) -
  (if address m ∈ ks then value m + fee m.receipt else 0)

variable {n : Nat} {c : Config} {par : Finality.Header} {s u v : State}
  {bs : List Nat} {xs : List (List Nat)} {m : Mark} {ms : List Mark}
  {k : Key} {ks : List Key}

def moved (z : PayInput.Case) : Int := if PayDispatch.blocked z then 0 else z.p.amount

theorem row_balance {z : PayInput.Case} {t : Tree} {b : Seal.Block}
    (ready : PayInput.Ready z) (rows : PayEvidence.Rows z par t [] b) (k : Key) :
    drops b.state.tree k = drops t k +
      ((if k = z.dst then moved z else 0) - (if k = z.src then moved z + z.p.fee else 0)) := by
  rw [drops,drops,RootTotals.decoded,RootTotals.decoded]
  by_cases l : k = z.src
  · rw [l,PaySequence.read_account rows.posted,PaySequence.read_account rows.source,
      if_neg ready.distinct,if_pos rfl]
    unfold PayEvidence.resultA moved
    cases PayDispatch.blocked z <;>
      simp [PayEffects.sender,RootEffects.sent,RootEffects.charged,RootEffects.send,
        RootEffects.thread,RootEffects.debit] <;> omega
  by_cases r : k = z.dst
  · rw [if_neg l,r,PaySequence.read_account rows.received,PaySequence.read_account rows.dest,
      if_pos rfl]
    unfold PayEvidence.resultB moved
    cases PayDispatch.blocked z <;> simp [PayEffects.recipient,RootEffects.received,
      RootEffects.credit,RootEffects.thread]
  have other := rows.frame k l (fun _ => r) (by simp)
  simp [RootView.read,other,l,r]

theorem movement (z : PayInput.Case) :
    value (PayResult.mark z) = moved z := by
  change (posting (PayExecute.receipt z)).amount = _
  rw [PayExecute.receipt,moved]
  split <;> rfl

theorem one {z : PayInput.Case} {t : Tree} {b : Seal.Block}
    (ready : PayInput.Ready z) (rows : PayEvidence.Rows z par t [] b)
    (source : z.src = accountKey z.p.src) (dest : z.dst = accountKey z.p.dst) (k : Key) :
    drops b.state.tree k = drops t k + delta k (PayResult.mark z) := by
  rw [row_balance ready rows,delta,recipient,address,movement]
  have pay : packet (PayResult.mark z).receipt = z.p := PayExecute.packet z
  have cost : fee (PayResult.mark z).receipt = z.p.fee := PayExecute.charge z
  rw [pay,cost,← source,← dest]

theorem at_index {e : StoredPayment.Crypto} {r : Activation.Rules} {t : Tree} {b : Seal.Block}
    {p : PaymentPacket.Packet} {x y : RootCodec.Row} (index : e.index = accountKey)
    (ready : PayInput.Ready (PaySchedule.input r e par t p x y))
    (rows : PayEvidence.Rows (PaySchedule.input r e par t p x y) par t [] b) (k : Key) :
    drops b.state.tree k = drops t k + delta k (PayResult.mark (PaySchedule.input r e par t p x y)) :=
  one ready rows (congrFun index p.src) (congrFun index p.dst) k

theorem posted (h : Step n c par s bs m v) (k : Key) :
    drops v.tree k = drops s.tree k + delta k m := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  rw [(List.cons.inj res.transaction.only).1]
  exact at_index (LedgerPayment.account_index _) res.protocol.ready res.rows k

theorem balance (tr : Trace n c par s xs ms v) (k : Key) :
    drops v.tree k = drops s.tree k + (ms.map (delta k)).sum := by
  induction tr with
  | nil => simp
  | cons h _ ih =>
    rw [ih,posted h,List.map_cons,List.sum_cons,Int.add_assoc]

theorem net_cons (fresh : k ∉ ks) (m : Mark) :
    net (k::ks) m = delta k m + net ks m := by
  unfold net delta
  rw [Roster.indicator_cons fresh,Roster.indicator_cons fresh]
  omega

theorem subtotal (h : Step n c par s bs m v) (unique : ks.Nodup) :
    total v.tree ks = total s.tree ks + net ks m := by
  induction ks with
  | nil => simp [total,net]
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have tailSum := ih tail
    rw [net_cons fresh]
    simp only [total,List.map_cons,List.sum_cons] at tailSum ⊢
    rw [posted h k,tailSum]
    omega

theorem net_change (tr : Trace n c par s xs ms v) (unique : ks.Nodup) :
    total v.tree ks = total s.tree ks + (ms.map (net ks)).sum := by
  induction tr with
  | nil => simp
  | cons h _ ih =>
    rw [ih,subtotal h unique,List.map_cons,List.sum_cons,Int.add_assoc]

theorem covered (tr : Trace n c par s xs ms v) (unique : ks.Nodup)
    (support : ∀ m ∈ ms, address m ∈ ks ∧ recipient m ∈ ks) :
    total v.tree ks + (BookSupply.fees ms).sum = total s.tree ks := by
  induction tr with
  | nil => simp [BookSupply.fees]
  | @cons s bs m u xs ms v h _ ih =>
    obtain ⟨source,dest⟩ := support m List.mem_cons_self
    have next := ih (fun q mem => support q (List.mem_cons_of_mem _ mem))
    have first := subtotal h unique
    rw [net,if_pos dest,if_pos source] at first
    simp only [BookSupply.fees,List.map_cons,List.sum_cons] at next ⊢
    omega

theorem source_dest (h : Step n c par s bs m v) :
    PaySequence.seq s.tree (address m) ≠ none ∧
    PaySequence.seq s.tree (recipient m) ≠ none := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  have a := (PaySequence.source res).1
  have b := (PaySequence.destination res).1
  rw [LedgerPayment.account_index] at a b
  rw [address,recipient,(BookSequence.marked res).1,a,b]
  exact ⟨by simp,by simp⟩

theorem involved (tr : Trace n c par s xs ms v) (can : Mutation.canonical s.tree) :
    ∀ m ∈ ms, address m ∈ PayUniverse.accounts s.tree ∧ recipient m ∈ PayUniverse.accounts s.tree := by
  induction tr with
  | nil => simp
  | @cons s bs m u xs ms v h _ ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl|later
    · rw [PayUniverse.members can,PayUniverse.members can]
      exact source_dest h
    rw [← BookSequence.stable (.cons h (.nil u)) can]
    exact ih (canonical h) q later

theorem frame_one {e : StoredPayment.Crypto} {r : Activation.Rules} {t : Tree} {b : Seal.Block}
    {p : PaymentPacket.Packet} {x y : RootCodec.Row} (index : e.index = accountKey)
    (rows : PayEvidence.Rows (PaySchedule.input r e par t p x y) par t [] b)
    (src : k ≠ accountKey p.src) (dst : k ≠ accountKey p.dst) :
    lookup k 0 b.state.tree = lookup k 0 t := by
  rw [← index] at src dst
  exact rows.frame k src (fun _ => dst) (by simp)

theorem outside (h : Step n c par s bs m v) (src : k ≠ address m)
    (dst : k ≠ recipient m) : lookup k 0 v.tree = lookup k 0 s.tree := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  rw [address,(BookSequence.marked res).1] at src
  rw [recipient,(BookSequence.marked res).1] at dst
  exact frame_one (LedgerPayment.account_index c) res.rows src dst

theorem frame (tr : Trace n c par s xs ms v) (others : ∀ m ∈ ms, k ≠ address m ∧ k ≠ recipient m) :
    lookup k 0 v.tree = lookup k 0 s.tree := by
  induction tr with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨src,dst⟩ := others _ List.mem_cons_self
    exact (ih (fun _ mem => others _ (List.mem_cons_of_mem _ mem))).trans (outside h src dst)

theorem unrecognized (tr : Trace n c par s xs ms v) (absent : RootView.read s.tree k = none) :
    lookup k 0 v.tree = lookup k 0 s.tree := by
  induction tr with
  | nil => rfl
  | @cons s bs m u xs ms v h _ ih =>
    have no : PaySequence.seq s.tree k = none := by rw [PaySequence.seq,absent]; rfl
    have unchanged := outside h (fun eq => (source_dest h).1 (eq ▸ no))
      (fun eq => (source_dest h).2 (eq ▸ no))
    exact (ih (by rw [RootView.read,unchanged]; exact absent)).trans unchanged

end
end XRPL.BookBalance
