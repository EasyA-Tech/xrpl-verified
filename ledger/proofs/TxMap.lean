import Settlement

/-! Transaction and metadata map for a mixed payment chain. Metadata bytes
    are supplied by the caller and are opaque. See ../TxMap.md. -/
namespace XRPL.TxMap
open SHAMap AccountJournal Pipeline Settlement
open scoped Classical
noncomputable section

abbrev Meta := Receipt → Blob

def bytes (ns : List Nat) : Blob :=
  ns.map (fun n => ⟨n % 256, Nat.mod_lt _ (by decide)⟩)

def raw (r : Receipt) := bytes (wire r)

def idInput (r : Receipt) : Blob := 84 :: 88 :: 78 :: 0 :: raw r

def txID (h : Hash) (r : Receipt) : Key := h (idInput r)

def frame (data : Blob) : Blob := bytes (Codec.vl data.length) ++ data

def payload (m : Meta) (r : Receipt) : Blob := frame (raw r) ++ frame (m r)

def Sized (m : Meta) (rs : List Receipt) : Prop := ∀ r ∈ rs, (m r).length ≤ 918744

def IDs (h : Hash) (rs : List Receipt) : Prop :=
  ∀ r ∈ rs, ∀ q ∈ rs, txID h r = txID h q → idInput r = idInput q

/-- Only account-leaf inputs are rewritten. -/
def retag : Blob → Blob
  | 77 :: 76 :: 78 :: 0 :: rest => 83 :: 78 :: 68 :: 0 :: rest
  | data => data

def txHash (h : Hash) : Hash := fun data => h (retag data)

def nodeInput (n : Node) := retag (SHAMap.encode n)

def nodeException (h : Hash) (x y : Node) : Prop :=
    (x ≠ .empty ∧ h (nodeInput x) = zeroDigest) ∨
    (y ≠ .empty ∧ h (nodeInput y) = zeroDigest) ∨
    (x ≠ .empty ∧ y ≠ .empty ∧ nodeInput x ≠ nodeInput y ∧ h (nodeInput x) = h (nodeInput y))

def txRootException (h : Hash) (s t : Tree) (k : Key) : Prop :=
  ∃ x ∈ walk (txHash h) k 0 s, ∃ y ∈ walk (txHash h) k 0 t, nodeException h x y

def insert (h : Hash) (m : Meta) (r : Receipt) : Mutation.Edit :=
  .insert (txID h r) (payload m r)

def build (h : Hash) (m : Meta) (rs : List Receipt) : Option Tree :=
  Mutation.commit .empty (rs.map (insert h m))

structure Built (h : Hash) (m : Meta) (rs : List Receipt) (t : Tree) : Prop where
  done : build h m rs = some t
  ok : Mutation.canonical t
  get : ∀ r ∈ rs, lookup (txID h r) 0 t = some (payload m r)
  absent : ∀ k, k ∉ rs.map (txID h) → lookup k 0 t = none
  proof : ∀ r ∈ rs, verifyProofPath (txHash h) (txID h r) (root (txHash h) t)
    (proofFor (txHash h) t (txID h r)) = some (payload m r)
  sizes : Sized m rs
  unique : (rs.map (txID h)).Nodup
  valid : ∀ r ∈ rs, PaymentPacket.Valid (packet r)

variable {e : Policy} {s u : State} {h : Hash} {m : Meta} {rs : List Receipt}
  {r q : Receipt} {t : Tree}

theorem leaf_preimage (data : Blob) (k : Key) :
    nodeInput (.leaf data k) = 83 :: 78 :: 68 :: 0 :: (data ++ List.ofFn k) := by rfl

theorem inner_preimage (children : Branch → Digest) :
    nodeInput (.inner children) = 77 :: 73 :: 78 :: 0 ::
      (List.ofFn (fun i => List.ofFn (children i))).flatten := by rfl

theorem digest_spec (h : Hash) (n : Node) :
    digest (txHash h) n = if n = .empty then zeroDigest else h (nodeInput n) := by
  cases n <;> simp [digest,txHash,nodeInput]

theorem node_injective {a b : Node} (same : nodeInput a = nodeInput b) : a = b := by
  let recover : Blob → Blob
    | 83 :: 78 :: 68 :: 0 :: rest => 77 :: 76 :: 78 :: 0 :: rest
    | data => data
  have back (n : Node) : recover (nodeInput n) = SHAMap.encode n := by cases n <;> rfl
  apply SHAMap.encode_injective
  rw [← back a,← back b,same]

theorem hash_exception {x y : Node} (problem : HashException (txHash h) x y) :
    nodeException h x y := by
  rcases problem with left | right | ⟨hx,hy,ne,eq⟩
  · exact Or.inl left
  · exact Or.inr (Or.inl right)
  exact Or.inr (Or.inr ⟨hx,hy,fun same => ne (congrArg SHAMap.encode (node_injective same)),eq⟩)

theorem different_maps {s t : Tree} (hs : Mutation.canonical s) (ht : Mutation.canonical t)
    (diff : s ≠ t) (same : root (txHash h) s = root (txHash h) t) :
    ∃ k, txRootException h s t k := by
  obtain ⟨k,x,hx,y,hy,problem⟩ := Mutation.distinct_states hs ht diff same
  exact ⟨k,x,hx,y,hy,hash_exception problem⟩

theorem bytes_exact {xs : List Nat} (ok : ∀ b ∈ xs, b < 256) :
    (bytes xs).map Fin.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    rw [show bytes (x::xs) = ⟨x%256, Nat.mod_lt _ (by decide)⟩ :: bytes xs by rfl]
    simp only [List.map_cons,Nat.mod_eq_of_lt (ok _ List.mem_cons_self),tail]

theorem raw_exact (v : PaymentPacket.Valid (packet r)) :
    (raw r).map Fin.val = wire r ∧ (raw r).length ≤ 918744 := by
  have exactBytes := bytes_exact (PaymentPacket.packet_bytes v)
  have count := congrArg List.length exactBytes
  rw [List.length_map] at count
  exact ⟨exactBytes,count.symm ▸ (PaymentPacket.size_bounds v).2⟩

theorem id_binding (vr : PaymentPacket.Valid (packet r)) (vq : PaymentPacket.Valid (packet q))
    (same : idInput r = idInput q) : wire r = wire q := by
  simp only [idInput,List.cons.injEq,true_and] at same
  rw [← (raw_exact vr).1,← (raw_exact vq).1,same]

theorem unframe {x y a b : Blob} (hx : x.length ≤ 918744) (hy : y.length ≤ 918744)
    (same : frame x ++ a = frame y ++ b) : x = y ∧ a = b := by
  have vals := congrArg (List.map Fin.val) same
  simp only [frame,List.map_append,List.append_assoc,
    bytes_exact (Codec.vl_wellformed _ hx).1,bytes_exact (Codec.vl_wellformed _ hy).1] at vals
  obtain ⟨len,_⟩ := Codec.vl_prefix_free hx hy vals
  simp only [frame,List.append_assoc,len,List.append_cancel_left_eq] at same
  exact List.append_inj same len

theorem payload_binding {m n : Meta} (vr : PaymentPacket.Valid (packet r))
    (vq : PaymentPacket.Valid (packet q)) (mr : (m r).length ≤ 918744)
    (nq : (n q).length ≤ 918744) (same : payload m r = payload n q) :
    wire r = wire q ∧ m r = n q := by
  obtain ⟨tx,meta⟩ := unframe (raw_exact vr).2 (raw_exact vq).2 same
  exact ⟨by rw [← (raw_exact vr).1,← (raw_exact vq).1,tx],
    (unframe (a := []) (b := []) mr nq (by simp [meta])).1⟩


theorem distinct_ids (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (ids : IDs h rs) : (rs.map (txID h)).Nodup := by
  have valid := valid_receipts chain
  have wires := unique_wire codec ok chain
  clear chain
  induction rs with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp wires
    refine List.nodup_cons.mpr ⟨?_,ih ?_ ?_ rest⟩
    · intro mem
      obtain ⟨q,hq,same⟩ := List.mem_map.mp mem
      have inside := List.mem_cons_of_mem r hq
      have eq := ids q inside r List.mem_cons_self same
      exact fresh (List.mem_map.mpr ⟨q,hq,
        id_binding (valid q inside) (valid r List.mem_cons_self) eq⟩)
    · exact fun a ha b hb => ids a (List.mem_cons_of_mem r ha) b (List.mem_cons_of_mem r hb)
    · exact fun a ha => valid a (List.mem_cons_of_mem r ha)

theorem insertion_ready (m : Meta) (nd : (rs.map (txID h)).Nodup) :
    Mutation.ready .empty (rs.map (insert h m)) := by
  constructor
  · rw [List.map_map]
    exact nd
  intro edit inside
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp inside
  rfl

theorem build_chain (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (fit : Sized m rs) (ids : IDs h rs) :
    ∃ t, Built h m rs t := by
  have nd := distinct_ids codec ok chain ids
  have ready := insertion_ready m nd
  have initial := Mutation.empty_canonical
  obtain ⟨t,done⟩ := (Mutation.ready_iff initial.1 ready.1).mp ready
  have get (r : Receipt) (hr : r ∈ rs) : lookup (txID h r) 0 t = some (payload m r) :=
    Mutation.committed_value initial.1 ready.1 done (List.mem_map_of_mem (f := insert h m) hr)
  refine ⟨t,done,Mutation.commit_canonical initial done,get,?_,?_,fit,nd,valid_receipts chain⟩
  · intro k outside
    rw [Mutation.untouched initial.1 done]
    · rfl
    intro ed inMap equal
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inMap
    exact outside (List.mem_map.mpr ⟨r,hr,equal⟩)
  · intro r hr
    rw [proofFor,complete,get r hr]


/-- Failure with admissible sizes forces a transaction-ID hash collision
    on two different original signed packets of this execution. -/
theorem failure_collision (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (fit : Sized m rs) (failed : build h m rs = none) :
    ∃ r ∈ rs, ∃ q ∈ rs, wire r ≠ wire q ∧ idInput r ≠ idInput q ∧
      h (idInput r) = h (idInput q) := by
  apply Classical.byContradiction
  intro missing
  have ids : IDs h rs := by
    intro r hr q hq same
    apply Classical.byContradiction
    intro diff
    exact missing ⟨r,hr,q,hq,fun eq => diff (by unfold idInput raw; rw [eq]),diff,same⟩
  obtain ⟨_,built⟩ := build_chain codec ok chain fit ids
  exact Option.noConfusion (failed.symm.trans built.done)

theorem lookup_iff (built : Built h m rs t) (k : Key) (b : Blob) :
    lookup k 0 t = some b ↔ ∃ r ∈ rs, txID h r = k ∧ payload m r = b := by
  constructor
  · intro seen
    by_cases hit : k ∈ rs.map (txID h)
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      exact ⟨r,hr,rfl,Option.some.inj ((built.get r hr).symm.trans seen)⟩
    · rw [built.absent k hit] at seen
      contradiction
  · rintro ⟨r,hr,rfl,rfl⟩
    exact built.get r hr

theorem insertion_order {qs : List Receipt} (built : Built h m rs t) (perm : rs.Perm qs) :
    build h m qs = some t := by
  obtain ⟨w,_,same⟩ := Mutation.journal_order Mutation.empty_canonical
    (insertion_ready m built.unique)
  have eq : t = w := Option.some.inj (built.done.symm.trans (same _ (.refl _)))
  rw [eq]
  exact same _ (perm.map _)

/-- A successful proof authenticates a transaction and metadata as a pair.
    Proofs are decoded lists of nodes, supplied leaf first. -/
theorem proof_binding {n : Meta} {path : List Node} {k : Key}
    (built : Built h m rs t) (valid : PaymentPacket.Valid (packet q))
    (size : (n q).length ≤ 918744)
    (accepted : verifyProofPath (txHash h) k (root (txHash h) t) path = some (payload n q)) :
    (∃ r ∈ rs, txID h r = k ∧ packet r = packet q ∧ m r = n q) ∨
    ∃ x ∈ walk (txHash h) k 0 t, ∃ y ∈ path, nodeException h x y := by
  by_cases seen : lookup k 0 t = some (payload n q)
  · obtain ⟨r,hr,eq,matchBytes⟩ := (lookup_iff built _ _).mp seen
    obtain ⟨tx,meta⟩ := payload_binding (built.valid r hr) valid (built.sizes r hr) size matchBytes
    exact Or.inl ⟨r,hr,eq,PaymentPacket.encode_injective (built.valid r hr) valid tx,meta⟩
  · obtain ⟨x,hx,y,hy,issue⟩ := false_proof_reduction accepted seen
    exact Or.inr ⟨x,hx,y,hy,hash_exception issue⟩

theorem same_map {qs : List Receipt} {n : Meta} (first : Built h m rs t)
    (second : Built h n qs t) (hr : r ∈ rs) :
    ∃ q ∈ qs, packet r = packet q ∧ m r = n q := by
  obtain ⟨q,hq,_,eq⟩ := (lookup_iff second _ _).mp (first.get r hr)
  obtain ⟨tx,meta⟩ := payload_binding (first.valid r hr) (second.valid q hq)
    (first.sizes r hr) (second.sizes q hq) eq.symm
  exact ⟨q,hq,PaymentPacket.encode_injective (first.valid r hr) (second.valid q hq) tx,meta⟩

theorem root_binding {qs : List Receipt} {n : Meta} {v : Tree}
    (first : Built h m rs t) (second : Built h n qs v)
    (same : root (txHash h) t = root (txHash h) v) (hr : r ∈ rs) :
    (∃ q ∈ qs, packet r = packet q ∧ m r = n q) ∨ txRootException h t v (txID h r) := by
  by_cases matchAt : lookup (txID h r) 0 t = lookup (txID h r) 0 v
  · obtain ⟨q,hq,_,eq⟩ := (lookup_iff second _ _).mp (matchAt.symm.trans (first.get r hr))
    obtain ⟨tx,meta⟩ := payload_binding (first.valid r hr) (second.valid q hq)
      (first.sizes r hr) (second.sizes q hq) eq.symm
    exact Or.inl ⟨q,hq,PaymentPacket.encode_injective (first.valid r hr) (second.valid q hq) tx,meta⟩
  · obtain ⟨x,hx,y,hy,issue⟩ := binding_reduction same matchAt
    exact Or.inr ⟨x,hx,y,hy,hash_exception issue⟩


theorem id_preimage (valid : PaymentPacket.Valid (packet r)) :
    (idInput r).map Fin.val = [84,88,78,0] ++ wire r := by
  change 84 :: 88 :: 78 :: 0 :: (raw r).map Fin.val = _
  rw [(raw_exact valid).1]
  rfl

theorem payload_exact (valid : PaymentPacket.Valid (packet r))
    (size : (m r).length ≤ 918744) :
    (payload m r).map Fin.val = Codec.vl (wire r).length ++ wire r ++
      Codec.vl (m r).length ++ (m r).map Fin.val := by
  obtain ⟨tx,bound⟩ := raw_exact valid
  have len := congrArg List.length tx
  rw [List.length_map] at len
  simp only [payload,frame,List.map_append,bytes_exact (Codec.vl_wellformed _ bound).1,
    bytes_exact (Codec.vl_wellformed _ size).1,tx,List.append_assoc]
  rw [len]

theorem transaction_leaf (h : Hash) (m : Meta) (r : Receipt) :
    digest (txHash h) (.leaf (payload m r) (txID h r)) =
    h (83 :: 78 :: 68 :: 0 :: (payload m r ++ List.ofFn (h (idInput r)))) := by
  rfl

theorem empty_map (h : Hash) (m : Meta) :
    build h m [] = some .empty ∧ root (txHash h) .empty = zeroDigest := ⟨rfl,rfl⟩

end
end XRPL.TxMap

#print axioms XRPL.TxMap.payload_exact
#print axioms XRPL.TxMap.payload_binding
#print axioms XRPL.TxMap.build_chain
#print axioms XRPL.TxMap.failure_collision
#print axioms XRPL.TxMap.root_binding
#print axioms XRPL.TxMap.proof_binding
