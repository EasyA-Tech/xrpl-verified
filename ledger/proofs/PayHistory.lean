import PayReceipt

/-! Replay admitted, mixed payment and reset receipts on a native-balance
    table. Relate the reconstructed callback stream to each metadata mark. -/
namespace XRPL.PayHistory
open SHAMap (Key Tree Hash)
open Pipeline (Policy State CodecOK)
open Settlement (Receipt packet posting fee affected Chain)
open StateTable (Base order)
open Record (Mark)
open PayReceipt (base changes journal Outcome)

abbrev Events := List (Key × Accounting.Change)

def balance (b : Base) (k : Key) := ((b k).map Accounting.held).getD 0

def ops (e : Policy) (b : Base) : Receipt → List StateTable.Command
  | .paid p => PayCharge.close (PayOps.pay (e.key p.src) (e.key p.dst)
      (balance b (e.key p.src)) (balance b (e.key p.dst)) p.amount p.fee) p.fee
  | .charged p f => PayCharge.close (PayOps.reset (e.key p.src)
      (balance b (e.key p.src)) p.fee) f

/-- Reconstruct the native write log, without reading intermediate trees
    or supplied metadata marks. The receipt stream is already admitted. -/
def replay (ks : List Key) (e : Policy) (b : Base) (header : Int) :
    List Receipt → Option (Base × Int × List Events)
  | [] => some (b,header,[])
  | r :: rs => do
    let t ← StateTable.run b (ops e b r)
    let (last,supply,rest) ← replay ks e (StateTable.result b t) (header-t.destroyed) rs
    return (last,supply,StateTable.events b t (order ks) :: rest)

inductive Walk (ks : List Key) (e : Policy) :
    Tree → Int → List Mark → List Events → Tree → Int → Prop where
  | nil (t : Tree) (supply : Int) : Walk ks e t supply [] [] t supply
  | cons {t supply r mid next cs ms log v final} (code : Nat)
      (hit : Outcome ks e t supply r mid next cs)
      (sorted : RootEffects.Sorted cs) (size : cs.length = RootReplay.count r)
      (ordinary : ∀ x ∈ cs, Footprint.Ordinary x)
      (more : Walk ks e mid next ms log v final) :
      Walk ks e t supply (⟨r,code,Footprint.nodes cs⟩ :: ms) (changes ks e t r :: log) v final

variable {e : Policy} {h : Hash} {height : Nat} {ks : List Key}
    {watch rs : List Receipt} {t v : Tree} {s u : State}
    {ms : List Mark} {code : Receipt → Nat} {log : List Events} {before after : Int}

theorem balance_base (t : Tree) (k : Key) : balance (base t) k = PayReceipt.prior t k := by
  unfold balance base PayReceipt.prior
  cases TreeUpdate.getRow t k <;> rfl

theorem ops_base (e : Policy) (t : Tree) (r : Receipt) : ops e (base t) r = journal e t r := by
  cases r <;> simp only [ops,balance_base,journal,PayReceipt.commands,fee]

theorem derive (codec : CodecOK e) (width : height < 2^32)
    (m : RootView.Mirror e h height watch s t) (sub : rs ⊆ watch)
    (cover : ∀ r ∈ rs, Roster.covers e ks (posting r)) (chain : Chain e s rs u)
    (exec : RootReplay.replay e h height code t rs = some (ms,v)) :
    ∃ log, Walk ks e t s.supply ms log v u.supply := by
  induction chain generalizing t ms with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj exec)
    exact ⟨[],.nil _ _⟩
  | @cons s bs r w rs u app _ ih =>
    have mem := sub List.mem_cons_self
    obtain ⟨mid,cs,first⟩ := RootReplay.step codec width m mem app
    have hit := PayReceipt.step width m mem app (cover _ List.mem_cons_self) first.run
    simp only [RootReplay.replay,first.run,Option.bind_eq_bind,Option.some_bind,
      Option.bind_eq_some] at exec
    obtain ⟨⟨ys,last⟩,done,eq⟩ := exec
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨tail,walk⟩ := ih first.post (fun _ mem => sub (List.mem_cons_of_mem _ mem))
      (fun q mem => cover q (List.mem_cons_of_mem _ mem)) done
    exact ⟨_,.cons _ hit first.order first.size first.ordinary walk⟩

theorem exact_replay (w : Walk ks e t before ms log v after) :
    replay ks e (base t) before (ms.map Mark.receipt) = some (base v,after,log) := by
  induction w with
  | nil => rfl
  | cons c hit _ _ _ _ ih =>
    rw [List.map_cons]
    simp only [replay,ops_base,hit.accepted.execution,Option.bind_eq_bind,Option.some_bind,hit.state]
    change (Option.bind (replay _ _ _ (_ - fee _) _) _) = _
    rw [← hit.header,ih]
    rfl

theorem history (w : Walk ks e t before ms log v after) :
    StateJournal.History (order ks) (base t) before (base v) after
      (ms.map fun z => fee z.receipt).sum (ms.map fun z => (packet z.receipt).fee).sum := by
  induction w with
  | nil => exact .nil _ _
  | cons c hit _ _ _ _ ih =>
    simp only [List.map_cons,List.sum_cons]
    refine StateJournal.History.cons hit.accepted ?_
    rw [hit.state]
    change StateJournal.History _ _ (_ - fee _) _ _ _ _
    rw [← hit.header]
    exact ih

theorem count (w : Walk ks e t before ms log v after) : log.length = ms.length := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp only [List.length_cons,ih]

theorem at_index (w : Walk ks e t before ms log v after) {i : Nat} {z : Mark}
    (idx : ms[i]? = some z) :
    ∃ old start new final cs,
      Outcome ks e old start z.receipt new final cs ∧
      RootEffects.Sorted cs ∧ cs.length = RootReplay.count z.receipt ∧
      (∀ x ∈ cs, Footprint.Ordinary x) ∧ z.body = Footprint.nodes cs ∧
      log[i]? = some (changes ks e old z.receipt) := by
  induction w generalizing i with
  | nil => simp at idx
  | cons c hit sorted size ordinary _ ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj idx
      exact ⟨_,_,_,_,_,hit,sorted,size,ordinary,rfl,rfl⟩
    | succ j => exact ih (i := j) idx

theorem fee_total (w : Walk ks e t before ms log v after) :
    (log.map (fun xs => Accounting.visit 0 (xs.map Prod.snd))).sum =
      -(ms.map fun z => fee z.receipt).sum ∧
    (ms.map fun z => fee z.receipt).sum + after = before := by
  induction w with
  | nil => simp
  | cons c hit _ _ _ _ ih =>
    simp only [List.map_cons,List.sum_cons,PayReceipt.net hit]
    have eq := hit.header
    omega

theorem summary (w : Walk ks e t before ms log v after) :
    let fees := (ms.map fun z => fee z.receipt).sum
    0 ≤ fees ∧ fees ≤ (ms.map fun z => (packet z.receipt).fee).sum ∧
    Accounting.total (StateJournal.snapshot (base v) (order ks)) + fees =
      Accounting.total (StateJournal.snapshot (base t) (order ks)) ∧
    after + fees = before ∧ (∀ k, k ∉ ks → base v k = base t k) := by
  obtain ⟨lo,hi,sum,burn,_⟩ := StateJournal.history_accounting (history w)
  exact ⟨lo,hi,sum,burn,fun k hk => StateJournal.history_frame (history w)
    (fun mem => hk ((StateTable.mem_order k ks).mp mem))⟩

variable {parent : Finality.Header} {clock : Seal.Timing} {block : Seal.Block}
    {items : List Closure.Item} {edits : List Mutation.Edit}

theorem closed (codec : CodecOK e)
    (cl : RootSeal.Closed e h parent clock s t items rs u edits ms block) :
    ∃ endTree log,
      Walk (affected e rs) e t parent.drops.val ms log endTree block.header.drops.val ∧
      replay (affected e rs) e (base t) parent.drops.val rs =
        some (base endTree,(block.header.drops.val : Int),log) ∧
      StateJournal.History (order (affected e rs)) (base t) parent.drops.val
        (base endTree) block.header.drops.val
        (rs.map fee).sum (rs.map fun r => (packet r).fee).sum ∧
      Mutation.commit endTree edits = some block.state.tree ∧
      (∀ k, RootTotals.untouched edits k → base endTree k = base block.state.tree k) ∧
      (∀ k ∈ affected e rs, base endTree k = base block.state.tree k) := by
  obtain ⟨_,endTree,tr,maintenance⟩ := cl.stored
  have width : block.header.seq.val < 2^32 := block.header.seq.isLt
  obtain ⟨log,w⟩ := derive codec width cl.start (fun _ hx => hx) (Settlement.covered e rs).2
    cl.checked.chain tr.run
  have first : s.supply = (parent.drops.val : Int) := cl.origin.supply
  have last : u.supply = (block.header.drops.val : Int) := cl.supply.symm.trans cl.header.supply
  rw [first,last] at w
  have same (k) (safe : RootTotals.untouched edits k) :
      base endTree k = base block.state.tree k :=
    (PayReceipt.frame (Mutation.untouched tr.post.storedOk.1 maintenance safe)).symm
  have play := exact_replay w
  rw [cl.receipts] at play
  refine ⟨endTree,log,w,play,
    ?_,maintenance,same,fun k mem => same k (RootTotals.affected_safe cl mem)⟩
  have hist := history w
  have fees : (rs.map fee).sum = (ms.map fun z => fee z.receipt).sum := by
    rw [← cl.receipts,List.map_map]; rfl
  have auth : (rs.map fun r => (packet r).fee).sum =
      (ms.map fun z => (packet z.receipt).fee).sum := by
    rw [← cl.receipts,List.map_map]; rfl
  rw [fees,auth]
  exact hist

/-- The indexed mark in the committed transaction tree and the reconstructed
    callback list at that same index share a typed change list. -/
theorem committed (codec : CodecOK e)
    (cl : RootSeal.Closed e h parent clock s t items rs u edits ms block)
    {i : Nat} {z : Mark} (idx : ms[i]? = some z) :
    ∃ (last : Base) (stream : List Events) (xs : Events) (cs : RootReplay.Changes),
      replay (affected e rs) e (base t) parent.drops.val rs =
        some (last,(block.header.drops.val : Int),stream) ∧
      stream[i]? = some xs ∧ PayOrderRows.decode cs = some xs ∧
      Accounting.visit 0 (xs.map Prod.snd) = -fee z.receipt ∧
      RootEffects.Sorted cs ∧ cs.length = RootReplay.count z.receipt ∧
      (∀ x ∈ cs, Footprint.Ordinary x) ∧
      Record.labels ms z.receipt = Footprint.raw i z.code cs ∧
      SHAMap.verifyProofPath (TxMap.txHash h) (TxMap.txID h z.receipt) block.header.txs
        (AccountJournal.proofFor (TxMap.txHash h) block.tx (TxMap.txID h z.receipt)) =
        some (TxMap.payload (Record.labels ms) z.receipt) := by
  obtain ⟨_,log,w,recall,_⟩ := closed codec cl
  obtain ⟨_,_,_,_,cs,hit,sorted,size,ordinary,body,matchIndex⟩ := at_index w idx
  obtain ⟨_,_,_,label,opening⟩ := RootSeal.committed_transaction codec cl idx
  refine ⟨_,log,_,cs,recall,matchIndex,hit.callbacks,PayReceipt.net hit,
    sorted,size,ordinary,?_,opening⟩
  rw [Footprint.raw,← body]
  exact ((Metadata.decode_iff ..).mp label).2.2

end XRPL.PayHistory
