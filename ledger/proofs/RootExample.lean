import RootSeal
import TreeUpdate
import PipelineWitness

/-! A parameterized two-row example. Signature policy is an equality test
    against an externally selected tuple. See ../RootExample.md. -/
namespace XRPL.RootExample
open SHAMap Pipeline Settlement RootEffects
open PipelineWitness (sender receiver senderNext receiverNext)
open RootCodec (Row project)
open PaymentPacket (Packet)
open scoped Classical
noncomputable section

def policy (key : Nat → Key) (p : Packet) : Policy :=
  {PipelineWitness.policy with
    key := key
    signer := fun k => if k = p.key then p.src else 0
    verify := fun k sig msg =>
      decide (k = p.key ∧ sig = p.sig ∧ msg = PaymentPacket.signingBytes p)}

def initial (key : Nat → Key) (p : Packet) : State :=
  ⟨TreeUpdate.pair (key p.src) (AccountJournal.witness (key p.src) sender)
    (key p.dst) (AccountJournal.witness (key p.dst) receiver),6000000⟩

def stored (key : Nat → Key) (p : Packet) (a b : Row) : Tree :=
  TreeUpdate.pair (key p.src) (RootCodec.encode a) (key p.dst) (RootCodec.encode b)

def parent (h : Hash) (t : Tree) : Finality.Header :=
  ⟨99,6000000,zeroDigest,zeroDigest,root h t,990,1000,10,0⟩

def timing : Seal.Timing := ⟨1010,10,true⟩

def normal : Routing.Flags := ⟨false,false,false,false,false,false,false,true⟩

def item (p : Packet) : Closure.Item := ⟨PaymentPacket.encode p,normal⟩

structure Profile (key : Nat → Key) (h : Hash) (p : Packet) (a b : Row) : Prop where
  valid : PaymentPacket.Valid p
  seq : p.seq = 1
  amount : p.amount = 1000000
  fee : p.fee = 12
  apart : key p.src ≠ key p.dst
  source : RootCodec.Valid a
  dest : RootCodec.Valid b
  srcID : a.address = p.src
  dstID : b.address = p.dst
  oldSource : project a = sender
  oldDest : project b = receiver
  threadSource : Compatible a (TxMap.txID h (.paid p)) 100
  threadDest : Compatible b (TxMap.txID h (.paid p)) 100

variable {key : Nat → Key} {h : Hash} {p : Packet} {a b : Row} {u : State}

theorem codec (key : Nat → Key) (p : Packet) : CodecOK (policy key p) :=
  ⟨PipelineWitness.codec.inverse,PipelineWitness.codec.canonical⟩

theorem matching_tuple (key : Nat → Key) (p : Packet) (k sig msg : List Nat) :
    (policy key p).verify k sig msg = true ↔
      k = p.key ∧ sig = p.sig ∧ msg = PaymentPacket.signingBytes p := by
  simp [policy]

theorem before (data : Profile key h p a b) :
    Mutation.canonical (initial key p).tree ∧
    readAt (policy key p) (initial key p) (key p.src) = some sender ∧
    readAt (policy key p) (initial key p) (key p.dst) = some receiver := by
  obtain ⟨ok,left,right⟩ := TreeUpdate.pair_ok data.apart
    (AccountJournal.witness (key p.src) sender) (AccountJournal.witness (key p.dst) receiver)
  rw [TreeUpdate.get_eq] at left right
  exact ⟨ok,(read_iff (codec ..) ..).mpr left,(read_iff (codec ..) ..).mpr right⟩

theorem old_rows (data : Profile key h p a b) :
    Mutation.canonical (stored key p a b) ∧
    RootView.read (stored key p a b) (key p.src) = some a ∧
    RootView.read (stored key p a b) (key p.dst) = some b := by
  obtain ⟨ok,left,right⟩ := TreeUpdate.pair_rows data.apart data.source data.dest
  exact ⟨ok,RootView.read_iff.mpr (TreeUpdate.getRow_iff.mp left),
    RootView.read_iff.mpr (TreeUpdate.getRow_iff.mp right)⟩

theorem checks (data : Profile key h p a b) :
    gate (policy key p) (initial key p) p sender receiver := by
  refine ⟨data.apart,(matching_tuple ..).mpr ⟨rfl,rfl,rfl⟩,?_,data.seq,?_,rfl,rfl,
    ?_,?_,by decide,?_,?_⟩
  · apply (Authorization.single_iff ..).mpr
    exact Or.inr ⟨rfl,by change p.src = if p.key = p.key then p.src else 0; rw [if_pos rfl]⟩
  · rw [data.seq]
    decide
  · exact (allowed_iff ..).mpr (Or.inr (Or.inl rfl))
  · change p.amount + max 1000000 p.fee ≤ 4000000
    rw [data.amount,data.fee]
    decide
  · change (4000000 : Int) + 2000000 ≤ 6000000
    decide
  · change (6000000 : Int) ≤ Accounting.cap
    decide

theorem application (data : Profile key h p a b) :
    ∃ u, Applied (policy key p) (initial key p) (PaymentPacket.encode p) p u sender receiver := by
  obtain ⟨ok,left,right⟩ := before data
  obtain ⟨u,run⟩ := can_apply (codec key p) ok data.valid left right (checks data)
  obtain ⟨x,y,app⟩ := (step_iff ..).mp run
  have sx : x = sender := Option.some.inj (app.source.symm.trans left)
  have dy : y = receiver := Option.some.inj (app.dest.symm.trans right)
  exact ⟨u,sx ▸ dy ▸ app⟩


theorem mirror (data : Profile key h p a b) :
    RootView.Mirror (policy key p) h 100 [.paid p] (initial key p) (stored key p a b) := by
  obtain ⟨ac,left,right⟩ := before data
  obtain ⟨sc,src,dst⟩ := old_rows data
  have sides (n : Nat) (see : RootView.watched [.paid p] n) : n = p.src ∨ n = p.dst := by
    obtain ⟨r,mem,eq⟩ := see
    obtain rfl := List.mem_singleton.mp mem
    exact eq
  refine ⟨ac,sc,?_,?_,?_⟩
  · intro n see
    change readAt _ _ (key n) = (RootView.read _ (key n)).map project
    rcases sides n see with rfl | rfl
    · simp [src,left,data.oldSource]
    · simp [dst,right,data.oldDest]
  · intro n see x hx
    change RootView.read _ (key n) = some x at hx
    rcases sides n see with rfl | rfl
    · obtain rfl := Option.some.inj (src.symm.trans hx)
      exact data.srcID
    · obtain rfl := Option.some.inj (dst.symm.trans hx)
      exact data.dstID
  · intro n see x hx q hq
    obtain rfl := List.mem_singleton.mp hq
    change RootView.read _ (key n) = some x at hx
    rcases sides n see with rfl | rfl
    · obtain rfl := Option.some.inj (src.symm.trans hx)
      exact data.threadSource
    · obtain rfl := Option.some.inj (dst.symm.trans hx)
      exact data.threadDest

theorem scheduled (data : Profile key h p a b)
    (app : Applied (policy key p) (initial key p) (PaymentPacket.encode p) p u sender receiver) :
    Closure.run (policy key p) (initial key p) (RootSeal.schedule [item p]) =
      some ([.paid p],u) := by
  have done := (step_iff (policy key p) (initial key p) (PaymentPacket.encode p) p u).mpr
    ⟨sender,receiver,app⟩
  have inputs := Routing.inputs_of_payment app
  have good := (Routing.step_iff_success (codec ..) (before data).1 inputs).mpr ⟨_,done⟩
  have dec : Routing.dispatch (policy key p) (initial key p) (PaymentPacket.encode p) normal =
      some .payment := by
    apply (Routing.dispatch_iff ..).mpr
    refine ⟨p,sender,receiver,inputs,?_⟩
    rw [good]
    rfl
  have tries : attempt (policy key p) (initial key p)
      (Routing.routed (PaymentPacket.encode p) .payment (initial key p)) = some (.paid p,u) := by
    simp [attempt,Routing.routed,Routing.Decision.route,done]
  change Closure.run (policy key p) (initial key p) [item p] = _
  rw [Closure.included (x := item p) dec tries]
  rfl

theorem close_block (data : Profile key h p a b)
    (app : Applied (policy key p) (initial key p) (PaymentPacket.encode p) p u sender receiver) :
    ∃ ms block, RootSeal.Closed (policy key p) h (parent h (stored key p a b)) timing
      (initial key p) (stored key p a b) [item p] [.paid p] u [] ms block := by
  have start : History.Represents h (parent h (stored key p a b))
      ⟨stored key p a b,(initial key p).supply⟩ := ⟨(old_rows data).1,rfl,rfl⟩
  have width : (parent h (stored key p a b)).seq.val + 1 < 256^4 := by
    change 99 + 1 < 256^4
    decide
  have ids : TxMap.IDs h [.paid p] := by
    intro x hx y hy _
    rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]
  exact RootSeal.construct (codec ..) start width (mirror data) (scheduled data app)
    (by simp) ids (by simp [Mutation.ready]) (by simp [Seal.separate]) timing

def afterSource (h : Hash) (p : Packet) (a : Row) :=
  sent a p (TxMap.txID h (.paid p)) 100

def afterDest (h : Hash) (p : Packet) (b : Row) :=
  received b p (TxMap.txID h (.paid p)) 100

def changes (key : Nat → Key) (h : Hash) (p : Packet) (a b : Row) :=
  paymentChanges (key p.src) (key p.dst) a b p (TxMap.txID h (.paid p)) 100

def mark (key : Nat → Key) (h : Hash) (p : Packet) (a b : Row) : Record.Mark :=
  ⟨.paid p,0,Footprint.nodes (changes key h p a b)⟩

def replaceRows (key : Nat → Key) (h : Hash) (p : Packet) (a b : Row) :=
  TreeUpdate.updateTwo (stored key p a b) (key p.src) (RootCodec.encode (afterSource h p a))
    (key p.dst) (RootCodec.encode (afterDest h p b))

theorem new_rows (data : Profile key h p a b) :
    RootCodec.Valid (afterSource h p a) ∧ RootCodec.Valid (afterDest h p b) ∧
    project (afterSource h p a) = senderNext ∧ project (afterDest h p b) = receiverNext := by
  have fee := data.fee
  have amount := data.amount
  have seq := data.seq
  have fit : p.seq + 1 < 2^32 := by omega
  have oldA : a.balance = 4000000 := congrArg AccountJournal.Account.balance data.oldSource
  have oldB : b.balance = 2000000 := congrArg AccountJournal.Account.balance data.oldDest
  refine ⟨sent_valid data.source (by decide) fit (by omega) (by omega),
    received_valid data.dest (by decide) (by omega) ?_,?_,?_⟩
  · rw [amount,oldB]
    decide
  · rw [afterSource,project_sent fit,data.oldSource]
    simp only [srcAfter,seq,fee,amount]
    rfl
  · rw [afterDest,project_received,data.oldDest]
    simp only [dstAfter,amount]
    rfl

theorem concrete_step (data : Profile key h p a b) :
    ∃ v, replaceRows key h p a b = some v ∧
      RootReplay.applyOne (policy key p) h 100 (stored key p a b) (.paid p) =
        some (v,changes key h p a b) := by
  obtain ⟨ok,left,right⟩ := old_rows data
  obtain ⟨v,store,_⟩ := RootReplay.store_pair ok data.apart left right
    (afterSource h p a) (afterDest h p b)
  refine ⟨v,?_,?_⟩
  · rw [replaceRows,TreeUpdate.updateTwo_eq]
    exact store
  · have k : (policy key p).key = key := rfl
    unfold afterSource afterDest at store
    simp [RootReplay.applyOne,packet,k,left,right,data.srcID,data.dstID,
      data.threadSource,data.threadDest,data.apart,store,changes]

variable {ms : List Record.Mark} {block : Seal.Block}

theorem exact_execution (data : Profile key h p a b)
    (cl : RootSeal.Closed (policy key p) h (parent h (stored key p a b)) timing
      (initial key p) (stored key p a b) [item p] [.paid p] u [] ms block) :
    replaceRows key h p a b = some block.state.tree ∧ ms = [mark key h p a b] := by
  obtain ⟨code,v,tr,empty⟩ := cl.stored
  have same : v = block.state.tree := Option.some.inj empty
  subst v
  have run := tr.run
  have height : block.header.seq.val = 100 := cl.sequence
  obtain ⟨w,replaced,step⟩ := concrete_step data
  simp only [height,RootReplay.replay,step,Option.bind_eq_bind,Option.some_bind,
    Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  obtain ⟨xs,log,_,_⟩ := cl.log
  have good := Record.valid_marks (codec key p) (before data).1 log _ List.mem_cons_self
  have zero : code (.paid p) = 0 := good.1
  rw [zero]
  exact ⟨replaced,rfl⟩


theorem no_extra {x y z : Key} (apart : x ≠ y) (a b : Blob) (s : z ≠ x) (d : z ≠ y) :
    lookup z 0 (TreeUpdate.pair x a y b) = none := by
  rw [Mutation.untouched Mutation.empty_canonical.1 (TreeUpdate.pair_eq apart a b).symm]
  · rfl
  · intro ed mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact Ne.symm s
    · exact Ne.symm d

theorem exact_tree {v : Tree} (data : Profile key h p a b)
    (replaced : replaceRows key h p a b = some v) :
    v = stored key p (afterSource h p a) (afterDest h p b) := by
  obtain ⟨va,vb,_⟩ := new_rows data
  obtain ⟨ok,src,dst,frame⟩ := TreeUpdate.updateTwo_rows (old_rows data).1 data.apart va vb replaced
  obtain ⟨canonical,left,right⟩ := TreeUpdate.pair_rows data.apart va vb
  apply Mutation.canonical_unique ok canonical
  intro k
  by_cases hs : k = key p.src
  · subst k
    exact (TreeUpdate.getRow_iff.mp src).2.trans (TreeUpdate.getRow_iff.mp left).2.symm
  by_cases hd : k = key p.dst
  · subst k
    exact (TreeUpdate.getRow_iff.mp dst).2.trans (TreeUpdate.getRow_iff.mp right).2.symm
  have eq := frame k hs hd
  rw [TreeUpdate.get_eq,TreeUpdate.get_eq] at eq
  rw [eq]
  exact (no_extra data.apart _ _ hs hd).trans (no_extra data.apart _ _ hs hd).symm

theorem metadata_bytes (key : Nat → Key) (h : Hash) (p : Packet) (a b : Row) :
    Record.labels [mark key h p a b] (.paid p) = Footprint.raw 0 0 (changes key h p a b) := by
  simp [Record.labels,Indexed.metadata,Indexed.position,Record.result,Record.nodes,
    Record.find,mark,Footprint.raw]

structure Success (key : Nat → Key) (h : Hash) (p : Packet) (a b : Row)
    (u : State) (block : Seal.Block) : Prop where
  closed : RootSeal.Closed (policy key p) h (parent h (stored key p a b)) timing
    (initial key p) (stored key p a b) [item p] [.paid p] u [] [mark key h p a b] block
  height : block.header.seq.val = 100
  supply : block.header.drops.val = 5999988
  debit : project (afterSource h p a) = senderNext
  credit : project (afterDest h p b) = receiverNext
  wrote : replaceRows key h p a b = some block.state.tree
  accounts : block.state.tree = stored key p (afterSource h p a) (afterDest h p b)
  transaction : block.tx = TreeUpdate.transaction h (Record.labels [mark key h p a b]) (.paid p)

theorem success (data : Profile key h p a b) :
    ∃ u block, Success key h p a b u block := by
  obtain ⟨u,ap⟩ := application data
  obtain ⟨ms,block,cl⟩ := close_block data ap
  obtain ⟨done,rfl⟩ := exact_execution data cl
  have accounting := (RootSeal.header_accounting cl).2.1
  change (block.header.drops.val : Int) + (p.fee + 0) = 6000000 at accounting
  rw [data.fee] at accounting
  obtain ⟨_,_,x,y⟩ := new_rows data
  exact ⟨u,block,cl,cl.sequence,by omega,x,y,done,exact_tree data done,
    Option.some.inj (cl.transactions.done.symm.trans (TreeUpdate.transaction_eq ..).symm)⟩


def child (key : Nat → Key) (h : Hash) (p : Packet) (a b : Row) : Finality.Header :=
  ⟨100,5999988,h (Finality.preimage (parent h (stored key p a b))),
    root (TxMap.txHash h) (TreeUpdate.transaction h (Record.labels [mark key h p a b]) (.paid p)),
    root h (stored key p (afterSource h p a) (afterDest h p b)),1000,1010,10,0⟩

theorem child_exact (result : Success key h p a b u block) :
    block.header = child key h p a b := by
  have cl := result.closed
  have tx := cl.txRoot.trans (congrArg (root (TxMap.txHash h)) result.transaction)
  have state := cl.header.digest.trans (congrArg (root h) result.accounts)
  have seq : block.header.seq = 100 := Fin.ext result.height
  have drops : block.header.drops = 5999988 := Fin.ext result.supply
  exact Finality.Header.mk.injEq .. |>.mpr
    ⟨seq,drops,cl.parentHash,tx,state,cl.prior,cl.clockTime,cl.resolution,cl.flags⟩

theorem metadata_length (data : Profile key h p a b) :
    let id := TxMap.txID h (.paid p)
    (Record.labels [mark key h p a b] (.paid p)).length =
      215 + linkBytes a id + linkBytes b id := by
  obtain ⟨u,ap⟩ := application data
  rw [← data.oldSource,← data.oldDest] at ap
  have formula := exact_payment 0 0 (key p.src) (key p.dst) ap data.source data.dest
    (by decide : 100 < 2^32) (TxMap.txID h (.paid p))
  rw [data.oldDest] at formula
  rw [metadata_bytes,changes,formula]
  simp only [receiver,if_true]
  omega

/-- Synthetic test values. A constant function makes the hash parameter
    explicit and demonstrates that the construction needs no global binding. -/
def demoHash : Hash := fun _ _ => 1
def priorID : Digest := fun _ => 2
def demoSource : Row := ⟨1,0,1,0,4000000,99,priorID⟩
def demoDest : Row := ⟨2,65536,3,0,2000000,99,priorID⟩

theorem demo_profile :
    Profile PipelineWitness.index demoHash PaymentPacket.fixture demoSource demoDest := by
  have distinct : priorID ≠ TxMap.txID demoHash (.paid PaymentPacket.fixture) := by
    intro same
    have clash : (2 : Fin 256) = 1 := congrFun same 0
    exact (by decide : (2 : Fin 256) ≠ 1) clash
  exact ⟨PaymentPacket.fixture_recognized.1,rfl,rfl,rfl,PipelineWitness.distinct_keys,
    (RootCodec.bounds_iff _).mp (by decide),(RootCodec.bounds_iff _).mp (by decide),
    rfl,rfl,rfl,rfl,fun clash => (distinct clash).elim,fun clash => (distinct clash).elim⟩

theorem nonvacuous :
    ∃ u block, Success PipelineWitness.index demoHash PaymentPacket.fixture
      demoSource demoDest u block ∧
      block.header = child PipelineWitness.index demoHash PaymentPacket.fixture demoSource demoDest ∧
      block.header.drops.val = 5999988 ∧
      (Record.labels [mark PipelineWitness.index demoHash PaymentPacket.fixture demoSource demoDest]
        (.paid PaymentPacket.fixture)).length = 291 := by
  obtain ⟨u,block,done⟩ := success demo_profile
  refine ⟨u,block,done,child_exact done,done.supply,?_⟩
  rw [metadata_length demo_profile]
  decide

end
end XRPL.RootExample

#print axioms XRPL.RootExample.application
#print axioms XRPL.RootExample.success
#print axioms XRPL.RootExample.child_exact
#print axioms XRPL.RootExample.metadata_length
#print axioms XRPL.RootExample.nonvacuous
