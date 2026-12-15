import CommonClaim
import RootBuilder

/-! A conservative extension of the metadata admissibility relation.
    The existing wire codec, indexing, mark collection, replay and builder
    are used unchanged. -/
namespace XRPL.ClaimLabels
open SHAMap Settlement Pipeline
open Record (Mark labels)
open TxMap (Meta Built)
open RootReplay (Trace)
open PaymentPacket (Packet)

/-- The extra label denotes an actual positive partial charge. -/
def PartialFee : Receipt → Prop
  | .paid _ => False
  | .charged p actual => 0 < actual ∧ actual < p.fee

def Allowed (r : Receipt) (code : Nat) : Prop :=
  Indexed.Allowed r code ∨ (code = 136 ∧ PartialFee r)

def supported (code : Nat) : Prop := Metadata.supported code ∨ code = 136

structure Inputs (rs : List Receipt) (result : Receipt → Nat) (nodes : Meta) : Prop where
  count : rs.length ≤ 2^32
  codes : ∀ r ∈ rs, Allowed r (result r)
  sizes : ∀ r ∈ rs, (nodes r).length ≤ 918733

variable {e : Policy} {s u : State} {h : Hash} {t v : Tree}
  {rs watch : List Receipt} {r : Receipt} {code result : Receipt → Nat} {nodes : Meta}
  {ms : List Mark} {i x : Nat} {z : Mark} {height : Nat} {p : Packet} {actual : Int}

theorem previous (old : Indexed.Allowed r x) : Allowed r x := Or.inl old

theorem compatibility : Indexed.Allowed r x ↔ Allowed r x ∧ x ≠ 136 := by
  constructor
  · intro old
    refine ⟨previous old,?_⟩
    cases r <;> simp [Indexed.Allowed] at old <;> omega
  rintro ⟨ok,ne⟩
  exact ok.resolve_right (fun conflict => ne conflict.1)

theorem supported_iff : supported x ↔
    x = 0 ∨ x = 104 ∨ x = 136 ∨ x = 139 ∨ x = 145 ∨ x = 147 := by
  unfold supported Metadata.supported
  omega

theorem shortfall_iff : Allowed r 136 ↔ PartialFee r := by
  have no : ¬Indexed.Allowed r 136 := fun old => (compatibility.mp old).2 rfl
  simp [Allowed,no]

theorem paid_iff : Allowed (.paid p) x ↔ x = 0 := by simp [Allowed,Indexed.Allowed,PartialFee]

theorem charged_iff : Allowed (.charged p actual) x ↔
    x = 104 ∨ (x = 136 ∧ 0 < actual ∧ actual < p.fee) ∨ x = 139 ∨ x = 145 ∨ x = 147 := by
  simp only [Allowed,Indexed.Allowed,PartialFee]
  omega

theorem facts (ok : Allowed r x) :
    supported x ∧ x < 256 ∧ x ≠ 255 ∧ (Ordered.paid r = true ↔ x = 0) := by
  cases r <;> simp [paid_iff,charged_iff,Ordered.paid,supported_iff] at ok ⊢ <;> omega

theorem old_inputs (old : Indexed.Inputs rs result nodes) : Inputs rs result nodes :=
  ⟨old.count,fun a mem => previous (old.codes a mem),old.sizes⟩

theorem inputs_iff :
    Indexed.Inputs rs result nodes ↔ Inputs rs result nodes ∧ ∀ a ∈ rs, result a ≠ 136 := by
  refine ⟨fun old => ⟨old_inputs old,fun a mem => (compatibility.mp (old.codes a mem)).2⟩,?_⟩
  rintro ⟨ok,ne⟩
  exact ⟨ok.count,fun a mem => compatibility.mpr ⟨ok.codes a mem,ne a mem⟩,ok.sizes⟩

/-- A newly admitted label has its own result byte. Replacing it with
    any formerly allowed result changes the envelope. -/
theorem distinguished (old : Indexed.Allowed r x) (a b : Blob) {j : Nat}
    (hi : i < 2^32) (hj : j < 2^32) :
    Metadata.encode i x a ≠ Metadata.encode j 136 b := by
  intro same
  exact (compatibility.mp old).2
    (Metadata.injective hi hj (Indexed.code_byte old) (by decide) same).2.1

theorem indexed_entry (nd : (rs.map packet).Nodup) (data : Inputs rs result nodes)
    (hit : rs[i]? = some r) :
    i < 2^32 ∧ Allowed r (result r) ∧ (Indexed.metadata rs result nodes r).length ≤ 918744 ∧
    Indexed.metadata rs result nodes r = Metadata.encode i (result r) (nodes r) ∧
    Metadata.decode (Indexed.metadata rs result nodes r) = some (i,result r,nodes r) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have width := Nat.lt_of_lt_of_le lt data.count
  have mem := List.mem_of_getElem? hit
  have label := data.codes r mem
  rw [Indexed.metadata,Indexed.position_exact nd hit]
  exact ⟨width,label,(Metadata.size_iff ..).mpr (data.sizes r mem),rfl,
    Metadata.roundtrip _ _ _ width (facts label).2.1⟩

theorem ordered (nd : (rs.map wire).Nodup) (data : Inputs rs result nodes) :
    Indexed.Order (Indexed.metadata rs result nodes) rs ∧
    Ordered.Faithful (Indexed.metadata rs result nodes) rs ∧
    TxMap.Sized (Indexed.metadata rs result nodes) rs := by
  have packetND := Indexed.distinct_packets nd
  constructor
  · intro j a hit
    obtain ⟨bound,ok,_,eq,_⟩ := indexed_entry packetND data hit
    exact ⟨bound,_,_,(facts ok).2.1,eq⟩
  constructor
  · intro j a hit
    obtain ⟨bound,ok,_,eq,_⟩ := indexed_entry packetND data hit
    exact ⟨bound,_,_,(facts ok).2.1,(facts ok).2.2.2,eq⟩
  intro a mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  exact (indexed_entry packetND data hit).2.2.1

theorem trace_inputs (tr : Trace e h height code watch t rs u ms v)
    (nd : (rs.map wire).Nodup) (len : rs.length ≤ 2^32)
    (allowed : ∀ a ∈ rs, Allowed a (code a)) :
    Inputs rs (Record.result ms) (Record.nodes ms) := by
  have nd' : ((ms.map Mark.receipt).map wire).Nodup := by rw [tr.receipts]; exact nd
  refine ⟨len,?_,?_⟩
  · intro a mem
    have orig := mem
    rw [← tr.receipts] at mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    rw [Record.result,Record.found nd' hb,(tr.generated b hb).1]
    exact allowed _ orig
  intro a mem
  rw [← tr.receipts] at mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  rw [Record.nodes,Record.found nd' hb]
  obtain ⟨bound,upper⟩ := RootReplay.bounded (tr.generated b hb).2
  omega

theorem metadata_at (tr : Trace e h height code watch t rs u ms v)
    (nd : (rs.map wire).Nodup) (len : rs.length ≤ 2^32)
    (allowed : ∀ a ∈ rs, Allowed a (code a)) (hit : ms[i]? = some z) :
    Metadata.decode (labels ms z.receipt) = some (i,z.code,z.body) ∧
    (labels ms z.receipt).length ≤ RootReplay.cap z.receipt ∧
    RootReplay.Produced z ∧ Allowed z.receipt z.code := by
  have mem := List.mem_of_getElem? hit
  obtain ⟨tag,gen⟩ := tr.generated z mem
  have nd' : ((ms.map Mark.receipt).map wire).Nodup := by rw [tr.receipts]; exact nd
  have atIndex : rs[i]? = some z.receipt := by
    rw [← tr.receipts,List.getElem?_map,hit]
    rfl
  obtain ⟨_,ok,_,eq,decoded⟩ := indexed_entry (Indexed.distinct_packets nd)
    (trace_inputs tr nd len allowed) atIndex
  rw [Record.labels,tr.receipts,eq]
  rw [eq] at decoded
  simp only [Record.result,Record.nodes,Record.found nd' mem,tag] at ok decoded ⊢
  exact ⟨decoded,by rw [Metadata.length_encode]; exact (RootReplay.bounded gen).1,gen,ok⟩


/-- The same transaction map and ordered commitment relations as the
    original projection, now for a broader receipt and result relation. -/
structure Certified (h : Hash) (rs : List Receipt) (ms : List Mark) (tx : Tree) : Prop where
  receipts : ms.map Mark.receipt = rs
  built : Built h (labels ms) rs tx
  order : Indexed.Order (labels ms) rs
  faithful : Ordered.Faithful (labels ms) rs
  index : ∀ (j : Nat) a, ms[j]? = some a →
    Metadata.decode (labels ms a.receipt) = some (j,a.code,a.body) ∧
    (labels ms a.receipt).length ≤ RootReplay.cap a.receipt ∧
    RootReplay.Produced a ∧ Allowed a.receipt a.code

theorem transaction_map (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (tr : Trace e h height code watch t rs u ms v)
    (len : rs.length ≤ 2^32) (allowed : ∀ a ∈ rs, Allowed a (code a))
    (ids : TxMap.IDs h rs) : ∃ tx, Certified h rs ms tx := by
  have nd := unique_wire codec ok chain
  have data := trace_inputs tr nd len allowed
  obtain ⟨order,faithful,size⟩ := ordered nd data
  have eq : labels ms = Indexed.metadata rs (Record.result ms) (Record.nodes ms) := by
    rw [Record.labels,tr.receipts]
  rw [← eq] at order faithful size
  obtain ⟨tx,built⟩ := TxMap.build_chain codec ok chain size ids
  exact ⟨tx,tr.receipts,built,order,faithful,fun _ _ hit => metadata_at tr nd len allowed hit⟩

theorem membership {tx : Tree} (cert : Certified h rs ms tx) (hit : ms[i]? = some z) :
    verifyProofPath (TxMap.txHash h) (TxMap.txID h z.receipt) (root (TxMap.txHash h) tx)
      (AccountJournal.proofFor (TxMap.txHash h) tx (TxMap.txID h z.receipt)) =
      some (TxMap.frame (TxMap.raw z.receipt) ++
        TxMap.frame (Metadata.encode i z.code z.body)) := by
  have mem : z.receipt ∈ rs := by
    rw [← cert.receipts]
    exact List.mem_map_of_mem (List.mem_of_getElem? hit)
  have eq := (Metadata.decode_iff ..).mp (cert.index _ _ hit).1
  rw [cert.built.proof _ mem,TxMap.payload,eq.2.2]

theorem shortfall_record {tx : Tree} (cert : Certified h rs ms tx)
    (hit : ms[i]? = some z) (tag : z.code = 136) :
    ∃ q f, z.receipt = .charged q f ∧ 0 < f ∧ f < q.fee ∧
      Metadata.decode (labels ms z.receipt) = some (i,136,z.body) ∧
      (labels ms z.receipt).length ≤ 151 := by
  obtain ⟨decoded,size,_,ok⟩ := cert.index _ _ hit
  rw [tag] at decoded ok
  have partialFee := shortfall_iff.mp ok
  cases eq : z.receipt with
  | paid q => rw [eq] at partialFee; contradiction
  | charged q f =>
    rw [eq] at partialFee decoded size
    exact ⟨q,f,rfl,partialFee.1,partialFee.2,decoded,size⟩

theorem agreement {tx ty : Tree} {qs : List Receipt} {ns : List Mark} {w : State}
    (left : Certified h rs ms tx) (right : Certified h qs ns ty)
    (src : Chain e s rs u) (dst : Chain e s qs w)
    (same : root (TxMap.txHash h) tx = root (TxMap.txHash h) ty)
    (safe : ∀ k, ¬TxMap.txRootException h tx ty k) :
    rs = qs ∧ u = w ∧ rs.map (labels ms) = qs.map (labels ns) :=
  Ordered.committed left.built right.built left.faithful right.faithful src dst same safe

open SHAHalf (hash accountKey)
variable {parent : Finality.Header} {clock : Seal.Timing} {b : Seal.Block}

/-- No system edits. Parent, account state, transaction map and header
    supply are related here independently of the original routing log. -/
structure Output (e : Policy) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (rs : List Receipt) (code : Receipt → Nat) (u : State)
    (ms : List Mark) (b : Seal.Block) : Prop where
  built : RootBuilder.build parent clock t rs code = some (ms,b)
  receipts : Certified hash rs ms b.tx
  stored : Trace e hash (parent.seq.val+1) code rs t rs u ms b.state.tree
  transactions : b.header.txs = root (TxMap.txHash hash) b.tx
  represented : History.Represents hash b.header b.state
  linked : Finality.linked hash b.header [parent]
  supply : b.state.supply = u.supply
  burn : (b.header.drops.val : Int) + (rs.map fee).sum = (parent.drops.val : Int)

theorem child_spec (p : Finality.Header) (timing : Seal.Timing) (state tx : Tree)
    (value : Int) (width : p.seq.val+1 < 256^4) (nonneg : 0 ≤ value)
    (limit : value.toNat < 256^8) (canon : Mutation.canonical state) :
    ∃ b, RootBuilder.child p timing state tx value = some b ∧
      b.state.tree = state ∧ b.tx = tx ∧ b.header.txs = root (TxMap.txHash hash) tx ∧
      History.Represents hash b.header b.state ∧ Finality.linked hash b.header [p] ∧
      b.state.supply = value ∧ (b.header.drops.val : Int) = value := by
  rw [RootBuilder.child,dif_pos ⟨width,nonneg,limit⟩]
  refine ⟨_,rfl,rfl,rfl,DigestBridge.restore_tx _,⟨canon,DigestBridge.restore_state _,?_⟩,
    ?_,rfl,?_⟩
  · change value = (value.toNat : Int)
    omega
  · simp only [Finality.linked,eq_self,true_and]
  change (value.toNat : Int) = value
  omega

theorem build (codec : CodecOK e) (real : e.key = accountKey)
    (origin : History.Represents hash parent ⟨t,s.supply⟩)
    (width : parent.seq.val + 1 < 256^4)
    (mirror : RootView.Mirror e hash (parent.seq.val+1) rs s t)
    (chain : Chain e s rs u) (len : rs.length ≤ 2^32)
    (allowed : ∀ a ∈ rs, Allowed a (code a)) (ids : TxMap.IDs hash rs)
    (clock : Seal.Timing) : ∃ ms b, Output e parent clock t rs code u ms b := by
  obtain ⟨marks,state,tr⟩ := RootReplay.trace codec width mirror
    (show rs ⊆ rs from fun _ mem => mem) chain code
  obtain ⟨tx,cert⟩ := transaction_map codec mirror.abstractOk chain tr len allowed ids
  have start : s.supply = (parent.drops.val : Int) := origin.supply
  obtain ⟨pos,_,eq,nonneg⟩ := fees chain
  have nonneg' := nonneg (by omega)
  have limit : u.supply.toNat < 256^8 := by have := parent.drops.isLt; omega
  obtain ⟨block,child,stateEq,txEq,rootEq,repr,link,supply,drops⟩ :=
    child_spec parent clock state tx u.supply width nonneg' limit tr.post.storedOk
  refine ⟨marks,block,?_,by rw [txEq]; exact cert,by rw [stateEq]; exact tr,
    by rw [txEq]; exact rootEq,repr,link,supply,by omega⟩
  have balance : (parent.drops.val : Int) - (rs.map fee).sum = u.supply := by omega
  rw [RootBuilder.build,← real,RootMachine.execute_eq,tr.run,Option.bind_eq_bind,
    Option.some_bind]
  simp only [TreeInsert.build_eq,cert.built.done,Option.bind_eq_bind,Option.some_bind,
    balance,child]

theorem singleton_id (h : Hash) (r : Receipt) : TxMap.IDs h [r] := by
  intro a ha b hb _
  obtain rfl := List.mem_singleton.mp ha
  obtain rfl := List.mem_singleton.mp hb
  rfl

theorem single_mark (out : Output e parent clock t [r] (fun _ => 136) u ms b) :
    ∃ body, ms = [⟨r,136,body⟩] ∧
      Metadata.decode (labels ms r) = some (0,136,body) ∧
      (labels ms r).length ≤ 151 ∧
      verifyProofPath (TxMap.txHash hash) (TxMap.txID hash r) b.header.txs
        (AccountJournal.proofFor (TxMap.txHash hash) b.tx (TxMap.txID hash r)) =
        some (TxMap.frame (TxMap.raw r) ++ TxMap.frame (Metadata.encode 0 136 body)) := by
  have list := out.receipts.receipts
  obtain ⟨z,eq,receipt⟩ := List.map_eq_singleton_iff.mp list
  have hit : ms[0]? = some z := by rw [eq]; rfl
  have tag := (out.stored.generated z (List.mem_of_getElem? hit)).1
  change z.code = 136 at tag
  obtain ⟨q,f,_,_,_,decoded,size⟩ := shortfall_record out.receipts hit tag
  have proof := membership out.receipts hit
  rw [receipt,tag] at proof
  rw [receipt] at decoded size
  rw [out.transactions]
  refine ⟨z.body,?_,decoded,size,proof⟩
  rw [eq,← receipt,← tag]

theorem shortfall_build {schedule : FeeSettings.Schedule} {a : RootCodec.Row} {seen : Bool}
    (codec : CodecOK e) (real : e.key = accountKey) (f : StoredPolicy.Fees)
    (origin : History.Represents hash parent ⟨t,s.supply⟩)
    (width : parent.seq.val + 1 < 256^4)
    (mirror : RootView.Mirror (StoredPolicy.policy e f hash t) hash (parent.seq.val+1)
      [.charged p a.balance] s t)
    (valid : PaymentPacket.Valid p) (source : RootView.read t (e.key p.src) = some a)
    (sig : e.verify p.key p.sig (PaymentPacket.signingBytes p) = true)
    (fit : p.seq + 1 < 2^32) (covered : a.balance ≤ s.supply) (cap : s.supply ≤ Accounting.cap)
    (low : CommonClaim.direct e schedule p (some a) seen = 136)
    (clock : Seal.Timing) :
    ∃ u ms b body,
      Output (StoredPolicy.policy e f hash t) parent clock t [.charged p a.balance]
        (fun _ => 136) u ms b ∧
      Pipeline.readAt e u (e.key p.src) =
        some ⟨0,a.sequence+1,(RootCodec.project a).passwordSpent⟩ ∧
      (b.header.drops.val : Int) + a.balance = (parent.drops.val : Int) ∧
      ms = [⟨.charged p a.balance,136,body⟩] ∧
      Metadata.decode (labels ms (.charged p a.balance)) = some (0,136,body) ∧
      (labels ms (.charged p a.balance)).length ≤ 151 ∧
      verifyProofPath (TxMap.txHash hash) (TxMap.txID hash (.charged p a.balance))
        b.header.txs (AccountJournal.proofFor (TxMap.txHash hash) b.tx
          (TxMap.txID hash (.charged p a.balance))) =
        some (TxMap.frame (TxMap.raw (.charged p a.balance)) ++
          TxMap.frame (Metadata.encode 0 136 body)) := by
  have watched : RootView.watched [.charged p a.balance] p.src :=
    ⟨_,List.mem_cons_self,Or.inl rfl⟩
  have src : Pipeline.readAt e s (e.key p.src) = some (RootCodec.project a) := by
    have agree := mirror.agree _ watched
    change Pipeline.readAt e s (e.key p.src) = (RootView.read t (e.key p.src)).map _ at agree
    rw [source] at agree
    exact agree
  obtain ⟨w,_,claim,after,_⟩ := CommonClaim.shortfall_reset codec mirror.abstractOk valid
    source src sig fit covered cap low f hash s
  have chain : Chain (StoredPolicy.policy e f hash t) s [.charged p a.balance] w :=
    .cons claim (.nil _)
  have partialFee : PartialFee (.charged p a.balance) :=
    ((CommonClaim.direct_shortfall valid (RootView.read_iff.mp source).1).mp low).2.2.2.2
  have allowed : ∀ z ∈ [Receipt.charged p a.balance], Allowed z 136 := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact shortfall_iff.mpr partialFee
  obtain ⟨marks,block,out⟩ := build (e := StoredPolicy.policy e f hash t)
    (code := fun _ => 136) ⟨codec.inverse,codec.canonical⟩
    real origin width mirror chain (by simp) allowed (singleton_id _ _) clock
  obtain ⟨body,eq,decoded,size,proof⟩ := single_mark out
  have burn := out.burn
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,fee] at burn
  exact ⟨w,marks,block,body,out,after,burn,eq,decoded,size,proof⟩

/-- Conversely, on the same unseen packet and source snapshot, every
    reset satisfying the extended 136 relation has common result 136. -/
theorem reason_exact {schedule : FeeSettings.Schedule} {a : RootCodec.Row}
    {f : StoredPolicy.Fees} {out : FeeOnly.Result} {bytes : List Nat}
    (source : RootView.read t (e.key out.packet.src) = some a)
    (claim : FeeOnly.Claim (StoredPolicy.policy e f h t) s bytes out (RootCodec.project a)) :
    Allowed (.charged out.packet out.fee) 136 ↔
      CommonClaim.direct e schedule out.packet (some a) false = 136 := by
  have checked := claim.ready.checks
  have valid := claim.ready.valid
  obtain ⟨enabled,derived⟩ := (StoredPolicy.master source).mp checked.authorized
  have seq : out.packet.seq = a.sequence := checked.seqEq
  have charge : out.fee = min out.packet.fee a.balance := (FeeOnly.limits claim).1
  rw [shortfall_iff,CommonClaim.direct_shortfall valid (RootView.read_iff.mp source).1]
  simp [PartialFee,seq,enabled,derived,charge]
  omega

theorem sample :
    Allowed (.charged PaymentPacket.fixture 11) 136 ∧
    ¬Allowed (.charged PaymentPacket.fixture 12) 136 ∧
    ¬Allowed (.charged PaymentPacket.fixture 0) 136 ∧
    ¬Allowed (.paid PaymentPacket.fixture) 136 ∧
    Metadata.decode (Metadata.encode 0 136 []) = some (0,136,[]) := by
  simp only [shortfall_iff,PartialFee,PaymentPacket.fixture]
  decide

#print axioms compatibility
#print axioms inputs_iff
#print axioms metadata_at
#print axioms transaction_map
#print axioms membership
#print axioms agreement
#print axioms build
#print axioms shortfall_build
#print axioms reason_exact

end XRPL.ClaimLabels
