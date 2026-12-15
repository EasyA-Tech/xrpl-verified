import RootLog

/-! Construct a child of the stored parent with computed account and
    transaction roots. The abstract policy acts on a distinct projection. -/
namespace XRPL.RootSeal
open SHAMap AccountJournal Pipeline Settlement RootView RootReplay RootLog
open Record Seal TxMap
open scoped Classical
noncomputable section

def schedule (xs : List Closure.Item) := (xs.map placeholder).map item

structure Closed (e : Policy) (h : Hash) (parent : Finality.Header) (clock : Timing)
    (s : State) (t : Tree) (items : List Closure.Item) (rs : List Receipt) (u : State)
    (edits : List Mutation.Edit) (ms : List Mark) (b : Block) : Prop where
  origin : History.Represents h parent ⟨t,s.supply⟩
  start : Mirror e h b.header.seq.val rs s t
  ran : Closure.run e s (schedule items) = some (rs,u)
  checked : Closure.Checked e s (schedule items) rs u
  stored : ∃ code v, Trace e h b.header.seq.val code rs t rs u ms v ∧
    Mutation.commit v edits = some b.state.tree
  maintenance : separate e edits
  post : Mirror e h b.header.seq.val rs u b.state.tree
  log : ∃ data, Log e s data ms u ∧ data.map item = schedule items ∧ Small data
  receipts : ms.map Mark.receipt = rs
  count : ms.length ≤ 2^32
  sequence : b.header.seq.val = parent.seq.val+1
  parentHash : b.header.parent = h (Finality.preimage parent)
  prior : b.header.prior = parent.time
  clockTime : b.header.time = clock.close
  resolution : b.header.resolution = clock.resolution
  flags : b.header.flags = (if clock.agreed then 0 else 1)
  transactions : Built h (labels ms) rs b.tx
  ordered : Ordered.Faithful (labels ms) rs
  txRoot : b.header.txs = root (txHash h) b.tx
  supply : b.state.supply = u.supply
  header : History.Represents h b.header b.state

variable {e : Policy} {h : Hash} {height : Nat} {rs : List Receipt} {s u : State}
   {t v : Tree} {ms : List Mark} {items : List Closure.Item}
   {code : Receipt → Nat} {parent : Finality.Header} {clock : Timing} {b : Block}
   {edits : List Mutation.Edit}

theorem maintenance (tr : Trace e h height code rs t rs u ms v)
    (ready : Mutation.ready t edits) (apart : separate e edits) :
    ∃ w, Mutation.commit v edits = some w ∧ Mirror e h height rs u w := by
  have ready' : Mutation.ready v edits := by
    refine ⟨ready.1,?_⟩
    intro ed mem
    have outside : ed.key ∉ affected e rs := by
      intro hit
      obtain ⟨p,_,same⟩ := (Roster.participants_mem ..).mp hit
      exact same.elim (apart ed mem _) (apart ed mem _)
    rw [tr.frame _ outside]
    exact ready.2 ed mem
  obtain ⟨w,hw⟩ := (Mutation.ready_iff tr.post.storedOk.1 ready'.1).mp ready'
  have same (n : Nat) : read w (e.key n) = read v (e.key n) := by
    have eq := Mutation.untouched tr.post.storedOk.1 hw (q := e.key n) (fun x hx => apart x hx n)
    simp only [RootView.read,eq]
  exact ⟨w,hw,tr.post.abstractOk,Mutation.commit_canonical tr.post.storedOk hw,
    fun n see => by rw [same,tr.post.agree n see],
    fun n see => by rw [same]; exact tr.post.name n see,
    fun n see => by rw [same]; exact tr.post.history n see⟩

theorem construct (codec : CodecOK e) (start : History.Represents h parent ⟨t,s.supply⟩)
    (width : parent.seq.val + 1 < 256^4)
    (m : Mirror e h (parent.seq.val + 1) rs s t)
    (hr : Closure.run e s (schedule items) = some (rs,u))
    (maxCount : rs.length ≤ 2^32) (ids : IDs h rs)
    (ready : Mutation.ready t edits) (apart : separate e edits) (clock : Timing) :
    ∃ ms b, Closed e h parent clock s t items rs u edits ms b := by
  obtain ⟨code,data,marks,v,tr,log,inputs,sz⟩ :=
    from_schedule codec width m (placeholders items) hr
  have checked := Closure.checked codec m.abstractOk hr
  have len : marks.length ≤ 2^32 := by simpa [← tr.receipts] using maxCount
  have conditions := Record.inputs codec m.abstractOk log len
  have nd := checked.distinct
  rw [← tr.receipts] at nd
  have faithful := Ordered.justified nd conditions
  have fit := (Indexed.ordered_entries (Indexed.distinct_packets nd) conditions).2
  change Ordered.Faithful (labels marks) _ at faithful
  change Sized (labels marks) _ at fit
  rw [tr.receipts] at faithful fit
  obtain ⟨tx,built⟩ := build_chain codec m.abstractOk checked.chain fit ids
  obtain ⟨state,commit,after⟩ := maintenance tr ready apart
  have orig : s.supply = (parent.drops.val : Int) := start.supply
  obtain ⟨lo,_,burn,pos⟩ := fees checked.chain
  have nonneg := pos (by omega)
  have limit : u.supply.toNat < 256^8 := by
    have := parent.drops.isLt
    omega
  let child : Finality.Header := ⟨⟨_,width⟩,⟨_,limit⟩,h (Finality.preimage parent),
    root (txHash h) tx,root h state,parent.time,clock.close,clock.resolution,if clock.agreed then 0 else 1⟩
  exact ⟨marks,⟨child,⟨state,u.supply⟩,tx⟩,start,m,hr,checked,⟨code,v,tr,commit⟩,apart,after,
    ⟨data,log,inputs,sz⟩,tr.receipts,len,rfl,rfl,rfl,rfl,rfl,rfl,built,faithful,rfl,rfl,
    after.storedOk,rfl,by change u.supply = (u.supply.toNat : Int); omega⟩

theorem header_accounting (cl : Closed e h parent clock s t items rs u edits ms b) :
    Finality.linked h b.header [parent] ∧
    (b.header.drops.val : Int) + (rs.map fee).sum = (parent.drops.val : Int) ∧
    b.header.drops.val ≤ parent.drops.val := by
  have old : s.supply = (parent.drops.val : Int) := cl.origin.supply
  have eq : (b.header.drops.val : Int) + (rs.map fee).sum = (parent.drops.val : Int) := by
    rw [← cl.header.supply,cl.supply,cl.checked.burn,old]
  have nonneg := (fees cl.checked.chain).1
  exact ⟨⟨cl.parentHash,cl.sequence,True.intro⟩,eq,by omega⟩

theorem committed_account (cl : Closed e h parent clock s t items rs u edits ms b)
    {n : Nat} {a : Account} (see : watched rs n) (hit : readAt e u (e.key n) = some a) :
    ∃ x, RootCodec.Valid x ∧ x.address = n ∧ RootCodec.project x = a ∧
      RootView.check h (e.key n) b.header.state (proofFor h b.state.tree (e.key n)) = some x := by
  rw [cl.header.digest]
  exact actual_proof cl.post see hit

theorem committed_transaction (codec : CodecOK e)
    (cl : Closed e h parent clock s t items rs u edits ms b)
    {i : Nat} {z : Mark} (hit : ms[i]? = some z) :
    Produced z ∧ z.code ≠ 145 ∧ (labels ms z.receipt).length ≤ cap z.receipt ∧
    Metadata.decode (labels ms z.receipt) = some (i,z.code,z.body) ∧
    verifyProofPath (txHash h) (txID h z.receipt) b.header.txs
      (proofFor (txHash h) b.tx (txID h z.receipt)) = some (payload (labels ms) z.receipt) := by
  obtain ⟨data,log,_,small⟩ := cl.log
  obtain ⟨code,v,tr,_⟩ := cl.stored
  have mem := List.mem_of_getElem? hit
  have gen := (tr.generated z mem).2
  have index := (Record.index_exact codec cl.start.abstractOk log cl.count hit).1
  have inList : z.receipt ∈ rs := by
    rw [← cl.receipts]
    exact List.mem_map_of_mem mem
  have length : (labels ms z.receipt).length ≤ cap z.receipt := by
    rw [(Metadata.decode_iff .. |>.mp index).2.2,Metadata.length_encode]
    exact (bounded gen).1
  rw [cl.txRoot]
  exact ⟨gen,no_oversize log small _ mem,length,index,cl.transactions.proof _ inList⟩

end
end XRPL.RootSeal
