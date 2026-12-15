import PayUniverse

/-! Finish a closed ledger after all transaction-level effects. The caller
    provides the post-transaction state, transaction map and remaining drops. -/
namespace XRPL.BookClose
open SHAMap (Tree Key lookup root verifyProofPath)
open SHAHalf (hash firstHalf)
open DigestBridge (stateRootBytes txRootBytes)
open HistoryPayment (Loaded)
open SkipEntry (Row)
open SkipClose (plan)
open PayInput (baseAt)
open AccountJournal (proofFor)

def finish (par : Finality.Header) (clock : Seal.Timing) (v tx : Tree) (drops : Fin (256^8))
    (old hist : Option Row) : Option Seal.Block := do
  let w ← SkipClose.apply v (plan hash par old hist)
  RootBuilder.child par clock w tx drops.val

structure Result (par : Finality.Header) (clock : Seal.Timing) (v tx : Tree)
    (drops : Fin (256^8)) (old hist : Option Row) (b : Seal.Block) : Prop where
  canonical : Mutation.canonical v
  loaded : Loaded hash v par.seq.val old hist
  maintenance : Mutation.commit v (plan hash par old hist) = some b.state.tree
  header : History.Represents hash b.header b.state
  tx : b.tx = tx
  txRoot : b.header.txs = root (TxMap.txHash hash) b.tx
  supply : b.state.supply = (drops.val : Int)
  amount : b.header.drops = drops
  sequence : b.header.seq.val = par.seq.val + 1
  parentHash : b.header.parent = SHAHalf.hash (Finality.preimage par)
  prior : b.header.prior = par.time
  clockTime : b.header.time = clock.close
  resolution : b.header.resolution = clock.resolution
  flags : b.header.flags = (if clock.agreed then 0 else 1)
  frame : ∀ k, (∀ ed ∈ plan hash par old hist, ed.key ≠ k) →
    lookup k 0 b.state.tree = lookup k 0 v
  edits : ∀ ed ∈ plan hash par old hist,
    lookup ed.key 0 b.state.tree = ed.value ∧
    verifyProofPath hash ed.key b.header.state (proofFor hash b.state.tree ed.key) = ed.value
  accounts : ∀ k, RootView.read b.state.tree k = RootView.read v k
  balances : ∀ other, baseAt other b.state.tree = baseAt other v

variable {par : Finality.Header} {clock : Seal.Timing} {v tx w : Tree} {drops : Fin (256^8)}
    {old hist : Option Row} {b : Seal.Block}

theorem hidden (canon : Mutation.canonical v) (loaded : Loaded hash v par.seq.val old hist)
    (done : Mutation.commit v (plan hash par old hist) = some w)
    {ed : Mutation.Edit} (mem : ed ∈ plan hash par old hist) :
    RootView.read v ed.key = none ∧ RootView.read w ed.key = none := by
  have seen := HistoryPayment.present loaded
  obtain ⟨⟨a,pre⟩,⟨r,post⟩⟩ := PayMaintenance.known mem seen
  have value := Mutation.committed_value canon.1 (SkipClose.ready_plan seen).1 done mem
  cases a <;> simp [RootView.read,pre,value,post,PayMaintenance.disjoint]

theorem preservation (canon : Mutation.canonical v) (loaded : Loaded hash v par.seq.val old hist)
    (done : Mutation.commit v (plan hash par old hist) = some w) (k : Key) :
    RootView.read w k = RootView.read v k := by
  by_cases found : ∃ ed ∈ plan hash par old hist, ed.key = k
  · obtain ⟨ed,mem,rfl⟩ := found
    obtain ⟨pre,post⟩ := hidden canon loaded done mem
    exact post.trans pre.symm
  have frame := Mutation.untouched canon.1 done (q := k)
    (fun ed mem eq => found ⟨ed,mem,eq⟩)
  rw [RootView.read,RootView.read,frame]

theorem replay (res : Result par clock v tx drops old hist b) :
    finish par clock v tx drops old hist = some b := by
  have width : par.seq.val+1 < 256^4 := by rw [← res.sequence]; exact b.header.seq.isLt
  have ok : par.seq.val+1 < 256^4 ∧ 0 ≤ (drops.val : Int) ∧ (drops.val : Int).toNat < 256^8 :=
    ⟨width,by omega,by simp⟩
  rw [finish,SkipClose.apply_eq,res.maintenance]
  change RootBuilder.child par clock b.state.tree tx drops.val = _
  rw [← res.tx,RootBuilder.child,dif_pos ok]
  have seq : (⟨_,ok.1⟩ : Fin (256^4)) = b.header.seq := Fin.ext res.sequence.symm
  have amount : (⟨_,ok.2.2⟩ : Fin (256^8)) = b.header.drops := by
    apply Fin.ext
    simp [res.amount]
  have state : firstHalf (stateRootBytes b.state.tree) = b.header.state :=
    (DigestBridge.restore_state _).trans res.header.digest.symm
  have txn : firstHalf (txRootBytes b.tx) = b.header.txs :=
    (DigestBridge.restore_tx _).trans res.txRoot.symm
  simp only [seq,amount,state,txn,← res.parentHash,← res.prior,← res.clockTime,
    ← res.resolution,← res.flags]
  rw [← res.supply]

theorem total (width : par.seq.val + 1 < 256^4) (canon : Mutation.canonical v)
    (loaded : Loaded hash v par.seq.val old hist) (clock : Seal.Timing) (tx : Tree)
    (drops : Fin (256^8)) :
    ∃ b, finish par clock v tx drops old hist = some b ∧ Result par clock v tx drops old hist b := by
  have present := HistoryPayment.present loaded
  have ready := SkipClose.ready_plan (p := par) present
  obtain ⟨w,done⟩ := (Mutation.ready_iff canon.1 ready.1).mp ready
  obtain ⟨parent,eq⟩ : ∃ parent, parent = SHAHalf.hash (Finality.preimage par) := ⟨_,rfl⟩
  let head : Finality.Header :=
    ⟨⟨_,width⟩,drops,parent,root (TxMap.txHash hash) tx,
     root hash w,par.time,clock.close,clock.resolution,if clock.agreed then 0 else 1⟩
  let child : Seal.Block := ⟨head,⟨w,drops.val⟩,tx⟩
  have good : Result par clock v tx drops old hist child := by
    unfold child head
    refine ⟨canon,loaded,done,⟨Mutation.commit_canonical canon done,rfl,rfl⟩,rfl,rfl,rfl,rfl,
      rfl,eq,rfl,rfl,rfl,rfl,fun _ away => Mutation.untouched canon.1 done away,?_,
      preservation canon loaded done,?_⟩
    · intro ed mem
      have value := Mutation.committed_value canon.1 ready.1 done mem
      refine ⟨value,?_⟩
      change verifyProofPath hash ed.key (root hash w) (proofFor hash w ed.key) = _
      rw [proofFor,SHAMap.complete,value]
    · intro other
      exact (PayMaintenance.preserved canon present (fun _ _ => rfl) done other).symm
  exact ⟨child,replay good,good⟩

theorem finish_iff (width : par.seq.val + 1 < 256^4) (canon : Mutation.canonical v)
    (loaded : Loaded hash v par.seq.val old hist) :
    finish par clock v tx drops old hist = some b ↔ Result par clock v tx drops old hist b := by
  constructor
  · intro hit
    obtain ⟨other,built,res⟩ := total width canon loaded clock tx drops
    cases Option.some.inj (built.symm.trans hit)
    exact res
  exact replay

theorem rejected (par : Finality.Header) (clock : Seal.Timing) (v tx : Tree)
    (drops : Fin (256^8)) (old hist : Option Row) :
    finish par clock v tx drops old hist = none ↔
      Mutation.commit v (plan hash par old hist) = none ∨ 256^4 ≤ par.seq.val + 1 := by
  rw [finish,SkipClose.apply_eq]
  cases Mutation.commit v (plan hash par old hist) with
  | none => simp
  | some w =>
    change RootBuilder.child par clock w tx drops.val = none ↔ _
    unfold RootBuilder.child
    split <;> simp <;> omega

theorem exact_iff (canon : Mutation.canonical v)
    (loaded : Loaded hash v par.seq.val old hist) :
    finish par clock v tx drops old hist = some b ↔ Result par clock v tx drops old hist b := by
  constructor
  · intro hit
    have width : par.seq.val + 1 < 256^4 := by
      apply Nat.lt_of_not_le
      intro fail
      rw [(rejected ..).mpr (.inr fail)] at hit
      contradiction
    exact (finish_iff width canon loaded).mp hit
  exact replay

theorem unique {c : Seal.Block} (left : Result par clock v tx drops old hist b)
    (right : Result par clock v tx drops old hist c) : b = c :=
  Option.some.inj ((replay left).symm.trans (replay right))

theorem linked (res : Result par clock v tx drops old hist b) :
    Finality.linked hash b.header [par] := ⟨res.parentHash,res.sequence,trivial⟩

theorem tx_path (res : Result par clock v tx drops old hist b) (k : Key) :
    verifyProofPath (TxMap.txHash hash) k b.header.txs
      (proofFor (TxMap.txHash hash) b.tx k) = lookup k 0 tx := by
  rw [res.txRoot,proofFor,SHAMap.complete,res.tx]

theorem state_path (res : Result par clock v tx drops old hist b) (k : Key) :
    verifyProofPath hash k b.header.state (proofFor hash b.state.tree k) =
      Mutation.replay k (lookup k 0 v) (plan hash par old hist) := by
  rw [res.header.digest,proofFor,SHAMap.complete]
  exact (Mutation.commit_correct res.canonical.1 res.maintenance).2 k

theorem account_path (res : Result par clock v tx drops old hist b) (k : Key) :
    RootView.check hash k b.header.state (proofFor hash b.state.tree k) = RootView.read v k := by
  rw [res.header.digest,proofFor,RootView.opening,res.accounts]

theorem neutral (res : Result par clock v tx drops old hist b) :
    PaySequence.Neutral v b.state.tree (plan hash par old hist) :=
  fun ed _ => res.accounts ed.key

theorem rows (res : Result par clock v tx drops old hist b) (k : Key) :
    TreeUpdate.getRow b.state.tree k = TreeUpdate.getRow v k := by
  rw [RootTotals.decoded,RootTotals.decoded,res.accounts]

theorem seq (res : Result par clock v tx drops old hist b) (k : Key) :
    PaySequence.seq b.state.tree k = PaySequence.seq v k := by
  rw [PaySequence.seq,PaySequence.seq,res.accounts]

theorem positive (res : Result par clock v tx drops old hist b) :
    PaySequence.Positive b.state.tree ↔ PaySequence.Positive v := by
  simp only [PaySequence.positive_iff,seq res]

theorem drops_at (res : Result par clock v tx drops old hist b) (k : Key) :
    RootTotals.drops b.state.tree k = RootTotals.drops v k := by
  rw [RootTotals.drops,RootTotals.drops,rows res]

theorem counter (res : Result par clock v tx drops old hist b) (k : Key) :
    RootTotals.counter b.state.tree k = RootTotals.counter v k := by
  rw [RootTotals.counter,RootTotals.counter,rows res]

theorem subtotal (res : Result par clock v tx drops old hist b) (ks : List Key) :
    RootTotals.total b.state.tree ks = RootTotals.total v ks := by
  rw [RootTotals.total,RootTotals.total,funext (drops_at res)]

theorem supported (res : Result par clock v tx drops old hist b) (ks : List Key) :
    ks.filter (fun k => (TreeUpdate.getRow b.state.tree k).isSome) =
      ks.filter (fun k => (TreeUpdate.getRow v k).isSome) := by
  simp only [rows res]

theorem accounts (res : Result par clock v tx drops old hist b) :
    PayUniverse.accounts b.state.tree = PayUniverse.accounts v := by
  refine StateJournal.strict_ext StateTable.rank _ _
    (StateTable.ascending _) (StateTable.ascending _) ?_
  intro k
  rw [PayUniverse.members res.header.ok,PayUniverse.members res.canonical,seq res]

theorem all_balances (res : Result par clock v tx drops old hist b) :
    RootTotals.total b.state.tree (PayUniverse.accounts b.state.tree) =
      RootTotals.total v (PayUniverse.accounts v) := by
  rw [accounts res,subtotal res]

theorem total_fee (res : Result par clock v tx drops old hist b)
    {fees : Int} (spent : (drops.val : Int) + fees = (par.drops.val : Int)) :
    b.state.supply + fees = (par.drops.val : Int) ∧
    (b.header.drops.val : Int) + fees = (par.drops.val : Int) := by
  rw [res.supply,res.amount]
  exact ⟨spent,spent⟩

end XRPL.BookClose
