import HistoryPayment

/-! Exact successful writes and authenticated output of a one-payment run. -/
namespace XRPL.PaymentResult
open SHAMap Pipeline Settlement RootEffects
open PaymentPacket (Packet)
open RootCodec (Row)
open StoredPayment (Accepted Closed derived)
open SHAHalf (hash)

def changed (e : Policy) (h : Hash) (height : Nat) (p : Packet) (x y : Row) :=
  paymentChanges (e.key p.src) (e.key p.dst) x y p (TxMap.txID h (.paid p)) height

def Effect (e : Policy) (h : Hash) (height : Nat) (p : Packet) (x y : Row)
    (t : Tree) (ms : List Record.Mark) : Prop :=
  let id := TxMap.txID h (.paid p)
  lookup (e.key p.src) 0 t = some (RootCodec.encode (sent x p id height)) ∧
  lookup (e.key p.dst) 0 t = some (RootCodec.encode (received y p id height)) ∧
  ms = [⟨.paid p,0,Footprint.nodes (changed e h height p x y)⟩]

variable {e : Policy} {h : Hash} {parent : Finality.Header} {clock : Seal.Timing}
  {p : Packet} {x y : Row} {s u : State} {t : Tree} {ms : List Record.Mark}
  {b : Seal.Block} {items : List Closure.Item} {edits : List Mutation.Edit}
  {bs : List Nat} {f : StoredPolicy.Fees} {c : StoredPayment.Crypto}

theorem exact_writes (codec : CodecOK e)
    (cl : RootSeal.Closed e h parent clock s t items [.paid p] u edits ms b)
    (src : RootView.read t (e.key p.src) = some x)
    (dst : RootView.read t (e.key p.dst) = some y)
    (left : x.address = p.src) (right : y.address = p.dst)
    (ne : e.key p.src ≠ e.key p.dst) :
    Effect e h b.header.seq.val p x y b.state.tree ms := by
  obtain ⟨code,v,tr,done⟩ := cl.stored
  let id := TxMap.txID h (.paid p)
  let height := b.header.seq.val
  have a : Compatible x id height := cl.start.history p.src
    ⟨_,List.mem_cons_self,Or.inl rfl⟩ x src _ List.mem_cons_self
  have d : Compatible y id height := cl.start.history p.dst
    ⟨_,List.mem_cons_self,Or.inr rfl⟩ y dst _ List.mem_cons_self
  obtain ⟨w,update,canon,postS,postD,_⟩ := RootReplay.store_pair cl.origin.ok ne src dst
    (sent x p id height) (received y p id height)
  have ap : RootReplay.applyOne e h height t (.paid p) =
      some (w,changed e h height p x y) := by
    simp only [RootReplay.applyOne,packet,src,dst,Option.bind_eq_bind,Option.some_bind,
      left,right,ne,a,d,not_true_eq_false,ne_eq,or_self,if_false,update,changed,id,height]
  have run := tr.run
  change RootReplay.replay e h height code t [.paid p] = some (ms,v) at run
  simp only [RootReplay.replay,ap,Option.bind_eq_bind,Option.some_bind,
    Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  obtain ⟨_,log,_⟩ := cl.log
  have good := Record.valid_marks codec cl.start.abstractOk log _ List.mem_cons_self
  have zero : code (.paid p) = 0 := good.1
  refine ⟨?_,?_,by rw [zero]⟩
  · rw [Mutation.untouched canon.1 done (fun ed member => cl.maintenance ed member p.src)]
    exact postS
  rw [Mutation.untouched canon.1 done (fun ed member => cl.maintenance ed member p.dst)]
  exact postD

theorem stored (ok : Accepted c f parent t bs p x y)
    (cl : Closed c f parent clock t bs p x y edits ms b) :
    Effect (derived c f t) hash b.header.seq.val p x y b.state.tree ms := by
  obtain ⟨_,closed⟩ := cl
  exact exact_writes (StoredPayment.codec ..) closed ok.src ok.dst
    ok.limits.source ok.limits.dest (StoredPayment.apart ok)

theorem commitment (cl : Closed c f parent clock t bs p x y edits ms b) :
    ∃ body, Metadata.decode (Record.labels ms (.paid p)) = some (0,0,body) ∧
      (Record.labels ms (.paid p)).length ≤ 291 ∧
      verifyProofPath (TxMap.txHash hash) (TxMap.txID hash (.paid p)) b.header.txs
        (AccountJournal.proofFor (TxMap.txHash hash) b.tx (TxMap.txID hash (.paid p))) =
        some (TxMap.payload (Record.labels ms) (.paid p)) := by
  obtain ⟨_,_,one,law⟩ := StoredPayment.header cl
  obtain ⟨z,eq⟩ := List.length_eq_one_iff.mp one
  have mem : z ∈ ms := by simp [eq]
  obtain ⟨r,zero⟩ := law z mem
  obtain ⟨_,closed⟩ := cl
  have hit : ms[0]? = some z := by simp [eq]
  obtain ⟨_,_,len,meta,proof⟩ := RootSeal.committed_transaction (StoredPayment.codec ..) closed hit
  rw [r] at len meta proof
  rw [zero] at meta
  exact ⟨_,meta,len,proof⟩

theorem summary {cfg : LedgerPayment.Config} (canon : Mutation.canonical t)
    (sep : HistoryPayment.Apart hash (LedgerPayment.auth cfg).index parent.seq.val)
    (success : HistoryPayment.build cfg parent clock t bs = some (ms,b)) :
    ∃ f p x y, LedgerPayment.Ready cfg parent t bs f p x y ∧
      LocalPayment.checked bs = some p ∧
      Activation.direct cfg.rules false true ((LocalPayment.structureOf p).map Nested.top) = true ∧
      Finality.linked hash b.header [parent] ∧
      (b.header.drops.val : Int) + p.fee = (parent.drops.val : Int) ∧
      Effect (derived (LedgerPayment.auth cfg) f t) hash b.header.seq.val p x y b.state.tree ms ∧
      ∃ body, Metadata.decode (Record.labels ms (.paid p)) = some (0,0,body) ∧
        (Record.labels ms (.paid p)).length ≤ 291 ∧
        verifyProofPath (TxMap.txHash hash) (TxMap.txID hash (.paid p)) b.header.txs
          (AccountJournal.proofFor (TxMap.txHash hash) b.tx (TxMap.txID hash (.paid p))) =
          some (TxMap.payload (Record.labels ms) (.paid p)) := by
  obtain ⟨old,hist,f,p,x,y,_,ok,closed⟩ := (HistoryPayment.build_iff canon sep).mp success
  obtain ⟨link,burn,_⟩ := StoredPayment.header closed
  exact ⟨_,_,_,_,ok,(LocalPayment.checked_iff ..).mpr ⟨ok.packet.valid,ok.packet.wire⟩,
    LedgerPayment.direct_flags _ _,link,burn,stored ok.packet closed,commitment closed⟩

end XRPL.PaymentResult
