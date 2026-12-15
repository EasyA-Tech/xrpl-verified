import PayProof

/-! Build an indexed transaction tree from ordered payment marks. Distinct
    transaction identifiers and wire bytes follow from successful insertion. -/
namespace XRPL.BookTx
open SHAMap
open Record (Mark labels)
open Settlement (Receipt packet wire)
open SHAHalf (hash)
open TxMap (txID txHash)
open AccountJournal (proofFor)

def receipts (ms : List Mark) := ms.map Mark.receipt
def ids (ms : List Mark) := (receipts ms).map (txID hash)
def build (ms : List Mark) := TreeInsert.build hash (labels ms) (receipts ms)

def Valid (ms : List Mark) :=
  ms.length ≤ 2^32 ∧
    ∀ m ∈ ms, PaymentPacket.Valid (packet m.receipt) ∧ Record.Good m

def payload (i : Nat) (m : Mark) :=
  TxMap.frame (TxMap.bytes (wire m.receipt)) ++
    TxMap.frame (Metadata.encode i m.code m.body)

structure Entry (ms : List Mark) (t : Tree) (digest : Digest) (i : Nat) (m : Mark) : Prop where
  bound : i < 2^32
  valid : PaymentPacket.Valid (packet m.receipt)
  good : Record.Good m
  found : Record.find m.receipt ms = m
  position : Indexed.position m.receipt (receipts ms) = i
  label : labels ms m.receipt = Metadata.encode i m.code m.body
  decoded : Metadata.decode (labels ms m.receipt) = some (i,m.code,m.body)
  size : (labels ms m.receipt).length ≤ 918744
  stored : TxMap.payload (labels ms) m.receipt = payload i m
  lookup : SHAMap.lookup (txID hash m.receipt) 0 t = some (payload i m)
  proof : verifyProofPath (txHash hash) (txID hash m.receipt) digest
    (proofFor (txHash hash) t (txID hash m.receipt)) = some (payload i m)

structure Certified (ms : List Mark) (t : Tree) : Prop where
  valid : Valid ms
  built : TxMap.Built hash (labels ms) (receipts ms) t
  wires : ((receipts ms).map wire).Nodup
  order : Indexed.Order (labels ms) (receipts ms)
  faithful : Ordered.Faithful (labels ms) (receipts ms)
  entry : ∀ i m, ms[i]? = some m → Entry ms t (root (txHash hash) t) i m

variable {ms ns : List Mark} {m n : Mark} {i j : Nat} {t u : Tree}
  {hd : Finality.Header} {k : Key} {d : Digest} {c : PayInput.Case}

theorem exists_iff (ms : List Mark) : (∃ t, build ms = some t) ↔ (ids ms).Nodup :=
  TreeInsert.build_iff _ _ _

theorem failure (ms : List Mark) : build ms = none ↔ ¬(ids ms).Nodup :=
  TreeInsert.build_failure _ _ _

theorem receipt_at (hit : ms[i]? = some m) : (receipts ms)[i]? = some m.receipt := by
  rw [receipts,List.getElem?_map,hit]; rfl

theorem valid_packet (ok : Valid ms) :
    ∀ r ∈ receipts ms, PaymentPacket.Valid (packet r) := by
  intro r mem
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
  exact (ok.2 m hm).1

theorem wires_of_ids (hk : (ids ms).Nodup) : ((receipts ms).map wire).Nodup := by
  apply List.pairwise_map.mpr
  refine (List.pairwise_map.mp hk).imp ?_
  intro a b ne same
  apply ne
  unfold txID TxMap.idInput TxMap.raw
  rw [same]

theorem inputs (ok : Valid ms) (nd : ((receipts ms).map wire).Nodup) :
    Indexed.Inputs (receipts ms) (Record.result ms) (Record.nodes ms) := by
  refine ⟨by simpa [receipts] using ok.1,?_,?_⟩
  · intro r hr
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
    rw [Record.result,Record.found nd hm]
    exact (ok.2 _ hm).2.1
  intro r hr
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
  rw [Record.nodes,Record.found nd hm]
  exact (ok.2 _ hm).2.2

theorem entry_of_built (ok : Valid ms)
    (made : TxMap.Built hash (labels ms) (receipts ms) t)
    (hit : ms[i]? = some m) : Entry ms t (root (txHash hash) t) i m := by
  have mem := List.mem_of_getElem? hit
  have valid := ok.2 _ mem
  have nd := wires_of_ids made.unique
  have atR := receipt_at hit
  have hr := List.mem_of_getElem? atR
  have found := Record.found nd mem
  have pos := Indexed.position_exact (Indexed.distinct_packets nd) atR
  have bound : i < 2^32 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose ok.1
  have eq : labels ms m.receipt = Metadata.encode i m.code m.body := by
    change Metadata.encode (Indexed.position m.receipt (receipts ms))
      (Record.find m.receipt ms).code (Record.find m.receipt ms).body = _
    rw [found,pos]
  have leaf : TxMap.payload (labels ms) m.receipt = payload i m := by
    rw [TxMap.payload,eq]; rfl
  refine ⟨bound,valid.1,valid.2,found,pos,eq,?_,made.sizes _ hr,leaf,?_,?_⟩
  · rw [eq,Metadata.roundtrip _ _ _ bound (Indexed.code_byte valid.2.1)]
  · rw [← leaf]; exact made.get _ hr
  rw [← leaf]; exact made.proof _ hr

theorem build_iff (ok : Valid ms) : build ms = some t ↔ Certified ms t := by
  constructor
  · intro done
    have nd := wires_of_ids ((exists_iff ms).mp ⟨_,done⟩)
    have data := inputs ok nd
    obtain ⟨order,size⟩ := Indexed.ordered_entries (Indexed.distinct_packets nd) data
    have made := TreeInsert.built_of_valid done size (valid_packet ok)
    exact ⟨ok,made,nd,order,Ordered.justified nd data,fun _ _ => entry_of_built ok made⟩
  intro cert
  rw [build,TreeInsert.build_eq]; exact cert.built.done

theorem header (cert : Certified ms t) (rooted : hd.txs = root (txHash hash) t)
    (hit : ms[i]? = some m) : Entry ms t hd.txs i m := by
  rw [rooted]
  exact cert.entry i m hit

theorem mark_good (h : PayInput.Ready c) : Record.Good (PayResult.mark c) := by
  obtain ⟨_,_,size,_⟩ := PayFootprint.stored h (PayExecute.id c) (i := 0) (by decide)
  constructor
  · simp only [PayResult.mark,PayExecute.receipt,PayDispatch.code]
    cases PayDispatch.blocked c <;> simp [Indexed.Allowed]
  exact (Metadata.size_iff 0 (PayDispatch.code c).toNat _).mp (Nat.le_trans size (by decide))

theorem mark_valid (h : PayInput.Ready c) (v : PaymentPacket.Valid c.p) :
    PaymentPacket.Valid (packet (PayResult.mark c).receipt) ∧ Record.Good (PayResult.mark c) := by
  refine ⟨?_,mark_good h⟩
  change PaymentPacket.Valid (packet (PayExecute.receipt c))
  rw [PayExecute.packet]; exact v

structure Payment (ms : List Mark) (t : Tree) (d : Digest) (i : Nat) (c : PayInput.Case) : Prop where
  entry : Entry ms t d i (PayResult.mark c)
  label : labels ms (PayExecute.receipt c) = PayFootprint.body c (PayExecute.id c) i
  decoded : Metadata.decode (labels ms (PayExecute.receipt c)) =
    some (i,(PayDispatch.code c).toNat,Footprint.nodes (PayResult.changes c))
  exact : (labels ms (PayExecute.receipt c)).length =
    PayFootprint.bytes c (PayDispatch.stage c) (PayExecute.id c)
  bound : (labels ms (PayExecute.receipt c)).length ≤
    if PayDispatch.blocked c then 151 else 291
  proof : verifyProofPath (txHash hash) (PayExecute.id c) d
    (proofFor (txHash hash) t (PayExecute.id c)) =
    some (TxMap.frame (TxMap.bytes (PaymentPacket.encode c.p)) ++
      TxMap.frame (PayFootprint.body c (PayExecute.id c) i))
  measured : ∀ dry, PayDispatch.observed c (PayExecute.id c) i dry = PayDispatch.request c dry
  candidate : ∀ dry, PayMetadata.candidate (PayInput.context c) (PayDispatch.data c)
    (PayDispatch.observed c (PayExecute.id c) i dry) = PayDispatch.retained c

theorem payment (h : PayInput.Ready c) (e : Entry ms t d i (PayResult.mark c)) :
    Payment ms t d i c := by
  have label : labels ms (PayExecute.receipt c) = PayFootprint.body c (PayExecute.id c) i :=
    e.label
  obtain ⟨dec,len,_,_⟩ := PayFootprint.stored h (PayExecute.id c) e.bound
  refine ⟨e,label,?_,?_,?_,?_,PayDispatch.measured h _ i,PayFootprint.first h _ i⟩
  · rw [label]; exact dec
  · rw [label]; exact len
  · rw [label]
    have size := PayFootprint.upper h (PayDispatch.stage c) (PayExecute.id c) i
      (PayDispatch.code c).toNat
    exact Nat.le_trans size (by unfold PayDispatch.stage; cases PayDispatch.blocked c <;> decide)
  have opening := e.proof
  change verifyProofPath _ (txID hash (PayExecute.receipt c)) _
    (proofFor _ _ (txID hash (PayExecute.receipt c))) =
    some (TxMap.frame (TxMap.bytes (wire (PayExecute.receipt c))) ++
      TxMap.frame (PayFootprint.body c (PayExecute.id c) i)) at opening
  rw [PayExecute.txID,Settlement.wire,PayExecute.packet] at opening
  exact opening

theorem payment_header (h : PayInput.Ready c) (cert : Certified ms t)
    (rooted : hd.txs = root (txHash hash) t) (hit : ms[i]? = some (PayResult.mark c)) :
    Payment ms t hd.txs i c := payment h (header cert rooted hit)

/-- Duplicate positions are distinct even when both carry exactly the same mark. -/
def Duplicate (ms : List Mark) :=
  ∃ (i j : Nat) (m n : Mark), i < j ∧ ms[i]? = some m ∧ ms[j]? = some n ∧
    txID hash m.receipt = txID hash n.receipt

theorem failure_iff_duplicate (ms : List Mark) : build ms = none ↔ Duplicate ms := by
  rw [failure,ids,receipts,List.map_map,List.Nodup,List.pairwise_map,List.pairwise_iff_getElem]
  simp only [Function.comp_apply]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro i j hi hj lt eq
    exact no ⟨i,j,_,_,lt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,eq⟩
  rintro ⟨i,j,m,n,lt,hi,hj,same⟩ nd
  obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact nd i j a b lt same

theorem unique_key {r q : Receipt} (nd : (ids ms).Nodup)
    (hr : r ∈ receipts ms) (hq : q ∈ receipts ms) (eq : txID hash r = txID hash q) : r = q := by
  have pair := List.pairwise_iff_getElem.mp (List.pairwise_map.mp nd)
  obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨ia,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨ib,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  by_cases lt : a < b
  · exact (pair a b ia ib lt eq).elim
  by_cases gt : b < a
  · exact (pair b a ib ia gt eq.symm).elim
  have : a = b := by omega
  subst b; rfl

theorem ids_iff (ok : Valid ms) :
    (ids ms).Nodup ↔ ((receipts ms).map wire).Nodup ∧ TxMap.IDs hash (receipts ms) := by
  constructor
  · intro nd
    exact ⟨wires_of_ids nd,fun _ hr _ hq eq =>
      congrArg TxMap.idInput (unique_key nd hr hq eq)⟩
  rintro ⟨nd,free⟩
  apply List.pairwise_map.mpr
  refine (List.pairwise_map.mp nd).imp_of_mem ?_
  intro a b ha hb ne same
  exact ne (TxMap.id_binding (valid_packet ok a ha) (valid_packet ok b hb)
    (free a ha b hb same))

theorem wire_iff (ok : Valid ms) (nd : ((receipts ms).map wire).Nodup) :
    (∃ t, build ms = some t) ↔ TxMap.IDs hash (receipts ms) := by
  rw [exists_iff,ids_iff ok]
  exact ⟨And.right,And.intro nd⟩

def Collision (ms : List Mark) :=
  ∃ r ∈ receipts ms, ∃ q ∈ receipts ms, wire r ≠ wire q ∧
    DigestBridge.HalfCollision (TxMap.idInput r) (TxMap.idInput q)

theorem collision_iff (ok : Valid ms) (nd : ((receipts ms).map wire).Nodup) :
    build ms = none ↔ Collision ms := by
  rw [failure,ids_iff ok]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨nd,?_⟩
    intro a ha b hb same
    apply Classical.byContradiction
    intro diff
    apply no
    refine ⟨a,ha,b,hb,?_,diff,(DigestBridge.half_eq ..).mp same⟩
    intro eq
    apply diff
    unfold TxMap.idInput TxMap.raw
    rw [eq]
  rintro ⟨a,ha,b,hb,_,diff,eq⟩ ⟨_,free⟩
  exact diff (free a ha b hb ((DigestBridge.half_eq ..).mpr eq))

theorem certified_iff (ok : Valid ms) :
    (∃ t, Certified ms t) ↔ (ids ms).Nodup := by
  simp only [← build_iff ok,exists_iff]

end XRPL.BookTx
