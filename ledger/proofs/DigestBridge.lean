import SHAHalf
import TxMap

/-! Concrete hash, transaction ID and metadata framing for native receipts.
    All statements about commitment failures identify explicit digest events. -/
namespace XRPL.DigestBridge
open SHAMap Settlement

def id (r : Settlement.Receipt) : SHAMap.Key :=
  TxMap.txID SHAHalf.hash r

def txHash : SHAMap.Hash := TxMap.txHash SHAHalf.hash

def payload (r : Settlement.Receipt) (meta : SHAMap.Blob) : SHAMap.Blob :=
  TxMap.payload (fun _ => meta) r

theorem id_eq (r : Receipt) : id r = TxMap.txID SHAHalf.hash r := rfl

theorem txHash_eq : txHash = TxMap.txHash SHAHalf.hash := rfl

theorem payload_eq (r : Receipt) (meta : Blob) :
    payload r meta = TxMap.payload (fun _ => meta) r := rfl

theorem payload_for (r : Receipt) (m : TxMap.Meta) :
    payload r (m r) = TxMap.payload m r := rfl


/-- Distinct byte strings with the same first 32 SHA-512 bytes. -/
def HalfCollision (x y : Blob) : Prop :=
  x ≠ y ∧ (SHAHalf.full x).take 32 = (SHAHalf.full y).take 32

theorem half_eq (x y : Blob) : SHAHalf.hash x = SHAHalf.hash y ↔
    (SHAHalf.full x).take 32 = (SHAHalf.full y).take 32 := by
  rw [← SHAHalf.hash_prefix,← SHAHalf.hash_prefix]
  exact ⟨congrArg List.ofFn,ofFn_unique⟩

theorem account_collision {a b : Nat} (ha : NativeWire.goodID a) (hb : NativeWire.goodID b)
    (diff : a ≠ b) (same : SHAHalf.accountKey a = SHAHalf.accountKey b) :
    HalfCollision (SHAHalf.accountInput a) (SHAHalf.accountInput b) :=
  ⟨fun eq => diff (SHAHalf.account_input_injective ha.2 hb.2 eq), (half_eq ..).mp same⟩

def stateInput (a : Nat) (data : Blob) : Blob :=
  SHAMap.encode (.leaf data (SHAHalf.accountKey a))

theorem state_layout (a : Nat) (data : Blob) :
    stateInput a data = [77,76,78,0] ++ data ++ List.ofFn (SHAHalf.accountKey a) := by
  simp only [stateInput,SHAMap.encode,List.cons_append,List.nil_append]

theorem state_length (a : Nat) (data : Blob) :
    (stateInput a data).length = data.length + 36 := by
  rw [state_layout]
  simp

theorem account_leaf_collision {a b : Nat} {x y : Blob}
    (ha : NativeWire.goodID a) (hb : NativeWire.goodID b) (diff : a ≠ b)
    (same : digest SHAHalf.hash (.leaf x (SHAHalf.accountKey a)) =
      digest SHAHalf.hash (.leaf y (SHAHalf.accountKey b))) :
    HalfCollision (SHAHalf.accountInput a) (SHAHalf.accountInput b) ∨
    HalfCollision (stateInput a x) (stateInput b y) := by
  by_cases sameKey : SHAHalf.accountKey a = SHAHalf.accountKey b
  · exact Or.inl (account_collision ha hb diff sameKey)
  · exact Or.inr ⟨fun eq => sameKey (Node.leaf.inj (encode_injective eq)).2,(half_eq ..).mp same⟩

variable {r q : Receipt} {x y : Blob}

theorem id_layout (vr : PaymentPacket.Valid (packet r)) :
    (TxMap.idInput r).map Fin.val = [84,88,78,0] ++ PaymentPacket.encode (packet r) :=
  TxMap.id_preimage vr

theorem id_length (vr : PaymentPacket.Valid (packet r)) :
    (TxMap.idInput r).length = 4 + (wire r).length ∧
    36 ≤ (TxMap.idInput r).length ∧ (TxMap.idInput r).length ≤ 918748 := by
  have eq := congrArg List.length (TxMap.id_preimage vr)
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at eq
  have size : 32 ≤ (wire r).length ∧ (wire r).length ≤ 918744 := PaymentPacket.size_bounds vr
  exact ⟨eq,by omega,by omega⟩

theorem id_prefix (r : Receipt) :
    List.ofFn (id r) = (SHAHalf.full (TxMap.idInput r)).take 32 :=
  by simp only [id,TxMap.txID,SHAHalf.hash_prefix]

theorem outcome_independent (p : PaymentPacket.Packet) (fee : Int) :
    id (.charged p fee) = id (.paid p) := by
  change SHAHalf.hash (TxMap.idInput (.charged p fee)) =
    SHAHalf.hash (TxMap.idInput (.paid p))
  apply congrArg SHAHalf.hash
  rfl

theorem id_collision (vr : PaymentPacket.Valid (packet r)) (vq : PaymentPacket.Valid (packet q))
    (different : packet r ≠ packet q) (same : id r = id q) :
    HalfCollision (TxMap.idInput r) (TxMap.idInput q) := by
  refine ⟨fun eq => different ?_,(half_eq ..).mp same⟩
  exact PaymentPacket.encode_injective vr vq (TxMap.id_binding vr vq eq)

theorem payload_layout (vr : PaymentPacket.Valid (packet r)) (size : x.length ≤ 918744) :
    (payload r x).map Fin.val = Codec.vl (wire r).length ++ wire r ++
      Codec.vl x.length ++ x.map Fin.val :=
  TxMap.payload_exact (m := fun _ => x) vr size

theorem payload_length (vr : PaymentPacket.Valid (packet r)) (size : x.length ≤ 918744) :
    (payload r x).length = (Codec.vl (wire r).length).length + (wire r).length +
      (Codec.vl x.length).length + x.length ∧
    (wire r).length + x.length + 2 ≤ (payload r x).length ∧
    (payload r x).length ≤ (wire r).length + x.length + 6 ∧
    (payload r x).length ≤ 1837494 := by
  have exactLen := congrArg List.length (payload_layout vr size)
  simp only [List.length_map,List.length_append] at exactLen
  have bound : (wire r).length ≤ 918744 := vr.limit
  have first := (Codec.vl_wellformed _ bound).2
  have second := (Codec.vl_wellformed _ size).2
  exact ⟨exactLen,by omega,by omega,by omega⟩

theorem payload_binding (vr : PaymentPacket.Valid (packet r)) (vq : PaymentPacket.Valid (packet q))
    (sx : x.length ≤ 918744) (sy : y.length ≤ 918744) (same : payload r x = payload q y) :
    packet r = packet q ∧ x = y := by
  obtain ⟨encoded,meta⟩ := TxMap.payload_binding (m := fun _ => x) (n := fun _ => y)
    vr vq sx sy same
  exact ⟨PaymentPacket.encode_injective vr vq encoded,meta⟩

def transactionInput (r : Receipt) (meta : Blob) : Blob :=
  TxMap.nodeInput (.leaf (payload r meta) (id r))

theorem transaction_layout (r : Receipt) (meta : Blob) :
    transactionInput r meta = [83,78,68,0] ++ payload r meta ++ List.ofFn (id r) := by
  rw [transactionInput,TxMap.leaf_preimage]
  simp only [List.cons_append,List.nil_append]

theorem transaction_digest (r : Receipt) (meta : Blob) :
    digest txHash (.leaf (payload r meta) (id r)) = SHAHalf.hash (transactionInput r meta) := rfl

theorem transaction_length (vr : PaymentPacket.Valid (packet r)) (size : x.length ≤ 918744) :
    (transactionInput r x).length = (payload r x).length + 36 ∧
      (transactionInput r x).length ≤ 1837530 := by
  have h := (payload_length vr size).2.2.2
  rw [transaction_layout]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn]
  omega

theorem transaction_leaf_collision (vr : PaymentPacket.Valid (packet r))
    (vq : PaymentPacket.Valid (packet q)) (sx : x.length ≤ 918744) (sy : y.length ≤ 918744)
    (different : packet r ≠ packet q ∨ x ≠ y)
    (same : digest txHash (.leaf (payload r x) (id r)) =
      digest txHash (.leaf (payload q y) (id q))) :
    HalfCollision (transactionInput r x) (transactionInput q y) := by
  rw [transaction_digest,transaction_digest] at same
  refine ⟨fun eq => ?_,(half_eq ..).mp same⟩
  obtain ⟨equal,meta⟩ := payload_binding vr vq sx sy
    (Node.leaf.inj (TxMap.node_injective eq)).1
  exact different.elim (fun f => f equal) (fun f => f meta)

theorem inner_input (children : Branch → Digest) :
    TxMap.nodeInput (.inner children) = SHAMap.encode (.inner children) ∧
      (TxMap.nodeInput (.inner children)).length = 516 ∧
      digest txHash (.inner children) = digest SHAHalf.hash (.inner children) := by
  have inputs : TxMap.nodeInput (.inner children) = SHAMap.encode (.inner children) := rfl
  refine ⟨inputs,?_,?_⟩
  case refine_2 =>
    rw [txHash_eq,TxMap.digest_spec,if_neg (by simp),inputs,digest] <;> simp
  have e := List.map_congr_left (g := fun _ => 32) (child_width children)
  rw [TxMap.inner_preimage]
  simp only [List.length_cons,List.length_flatten,e,List.map_const',List.length_ofFn,
    List.sum_replicate_nat]

/-- Either a nonempty node has the distinguished empty digest, or two
    different nonempty node encodings have equal first halves. -/
def ExceptionOn (enc : Node → Blob) (a b : Node) : Prop :=
  (a ≠ .empty ∧ (SHAHalf.full (enc a)).take 32 = List.ofFn zeroDigest) ∨
  (b ≠ .empty ∧ (SHAHalf.full (enc b)).take 32 = List.ofFn zeroDigest) ∨
  (a ≠ .empty ∧ b ≠ .empty ∧ HalfCollision (enc a) (enc b))

theorem state_exception {a b : Node} (e : HashException SHAHalf.hash a b) :
    ExceptionOn SHAMap.encode a b := by
  rcases e with ⟨na,z⟩|⟨nb,z⟩|⟨na,nb,ne,eq⟩
  · exact Or.inl ⟨na,by rw [← SHAHalf.hash_prefix,z]⟩
  · exact Or.inr (Or.inl ⟨nb,by rw [← SHAHalf.hash_prefix,z]⟩)
  · exact Or.inr (Or.inr ⟨na,nb,ne,(half_eq ..).mp eq⟩)

theorem transaction_exception {a b : Node} (e : TxMap.nodeException SHAHalf.hash a b) :
    ExceptionOn TxMap.nodeInput a b := by
  rcases e with ⟨na,z⟩|⟨nb,z⟩|⟨na,nb,ne,eq⟩
  · exact Or.inl ⟨na,by rw [← SHAHalf.hash_prefix,z]⟩
  · exact Or.inr (Or.inl ⟨nb,by rw [← SHAHalf.hash_prefix,z]⟩)
  · exact Or.inr (Or.inr ⟨na,nb,ne,(half_eq ..).mp eq⟩)

variable {s t : Tree} {k : Key} {m n : TxMap.Meta} {rs qs : List Receipt}

theorem state_root_binding (same : root SHAHalf.hash s = root SHAHalf.hash t)
    (different : lookup k 0 s ≠ lookup k 0 t) :
    ∃ a ∈ walk SHAHalf.hash k 0 s, ∃ b ∈ walk SHAHalf.hash k 0 t,
      ExceptionOn SHAMap.encode a b := by
  obtain ⟨a,ha,b,hb,problem⟩ := binding_reduction same different
  exact ⟨a,ha,b,hb,state_exception problem⟩

theorem canonical_state_binding (hs : Mutation.canonical s) (ht : Mutation.canonical t)
    (same : root SHAHalf.hash s = root SHAHalf.hash t) (different : s ≠ t) :
    ∃ k, ∃ a ∈ walk SHAHalf.hash k 0 s, ∃ b ∈ walk SHAHalf.hash k 0 t,
      ExceptionOn SHAMap.encode a b := by
  obtain ⟨k',a,ha,b,hb,problem⟩ := Mutation.distinct_states hs ht different same
  exact ⟨k',a,ha,b,hb,state_exception problem⟩

theorem account_path_binding {account : Nat} {path : List Node} {data : Blob}
    (ok : verifyProofPath SHAHalf.hash (SHAHalf.accountKey account) (root SHAHalf.hash t)
      path = some data) (different : lookup (SHAHalf.accountKey account) 0 t ≠ some data) :
    ∃ a ∈ walk SHAHalf.hash (SHAHalf.accountKey account) 0 t, ∃ b ∈ path,
      ExceptionOn SHAMap.encode a b := by
  obtain ⟨a,ha,b,hb,problem⟩ := false_proof_reduction ok different
  exact ⟨a,ha,b,hb,state_exception problem⟩

theorem build_failure {e : Pipeline.Policy} {u v : Pipeline.State}
    (codec : Pipeline.CodecOK e) (ok : Mutation.canonical u.tree)
    (chain : Chain e u rs v) (fit : TxMap.Sized m rs)
    (failed : TxMap.build SHAHalf.hash m rs = none) :
    ∃ r ∈ rs, ∃ q ∈ rs, wire r ≠ wire q ∧ HalfCollision (TxMap.idInput r) (TxMap.idInput q) := by
  obtain ⟨a,ha,b,hb,diff,ne,eq⟩ := TxMap.failure_collision codec ok chain fit failed
  exact ⟨a,ha,b,hb,diff,ne,(half_eq ..).mp eq⟩

theorem transaction_path_binding {path : List Node}
    (built : TxMap.Built SHAHalf.hash m rs t) (valid : PaymentPacket.Valid (packet q))
    (size : x.length ≤ 918744)
    (accepted : verifyProofPath txHash k (root txHash t) path = some (payload q x)) :
    (∃ r ∈ rs, id r = k ∧ packet r = packet q ∧ m r = x) ∨
    ∃ a ∈ walk txHash k 0 t, ∃ b ∈ path, ExceptionOn TxMap.nodeInput a b := by
  rcases TxMap.proof_binding (n := fun _ => x) built valid size accepted with hit|bad
  · exact Or.inl hit
  · obtain ⟨a,ha,b,hb,problem⟩ := bad
    exact Or.inr ⟨a,ha,b,hb,transaction_exception problem⟩

theorem transaction_root_binding
    (left : TxMap.Built SHAHalf.hash m rs s) (right : TxMap.Built SHAHalf.hash n qs t)
    (same : root txHash s = root txHash t) (member : r ∈ rs) :
    (∃ q ∈ qs, packet r = packet q ∧ m r = n q) ∨
    ∃ a ∈ walk txHash (id r) 0 s, ∃ b ∈ walk txHash (id r) 0 t,
      ExceptionOn TxMap.nodeInput a b := by
  rcases TxMap.root_binding left right same member with hit|bad
  · exact Or.inl hit
  · obtain ⟨a,ha,b,hb,problem⟩ := bad
    exact Or.inr ⟨a,ha,b,hb,transaction_exception problem⟩


/-- Byte-list evaluation prevents repeated SHA work when consuming every
    byte of an indexed child digest. The expression tree is visited once. -/
def rootBytes (tx : Bool) : Tree → Blob
  | .empty => List.replicate 32 0
  | .leaf data key =>
      let tag : Blob := if tx then [83,78,68,0] else [77,76,78,0]
      (SHAHalf.full (tag ++ data ++ List.ofFn key)).take 32
  | .inner children =>
      let rows := List.ofFn (fun i => rootBytes tx (children i))
      (SHAHalf.full ([77,73,78,0] ++ rows.flatten)).take 32

def stateRootBytes (t : Tree) := rootBytes false t
def txRootBytes (t : Tree) := rootBytes true t

def treeHash (tx : Bool) : SHAMap.Hash := if tx then txHash else SHAHalf.hash

theorem leaf_digest_bytes (tx : Bool) (data : Blob) (k : Key) :
    List.ofFn (digest (treeHash tx) (.leaf data k)) =
      (SHAHalf.full ((if tx then [83,78,68,0] else [77,76,78,0]) ++
        data ++ List.ofFn k)).take 32 := by
  cases tx
  · simp only [treeHash,Bool.false_eq_true,if_false,digest,SHAHalf.hash_prefix,
      SHAMap.encode,List.cons_append,List.nil_append]
  · simp only [treeHash,if_true,txHash_eq,TxMap.digest_spec,
      show Node.leaf data k ≠ .empty by simp, if_false, TxMap.leaf_preimage,
      SHAHalf.hash_prefix,List.cons_append,List.nil_append]

theorem inner_digest_bytes (tx : Bool) (children : Branch → Digest) :
    List.ofFn (digest (treeHash tx) (.inner children)) =
      (SHAHalf.full ([77,73,78,0] ++
        (List.ofFn (fun i => List.ofFn (children i))).flatten)).take 32 := by
  have eq : digest (treeHash tx) (.inner children) = digest SHAHalf.hash (.inner children) := by
    cases tx
    · rfl
    · exact (inner_input children).2.2
  rw [eq]
  simp only [digest,SHAHalf.hash_prefix,SHAMap.encode,List.cons_append,List.nil_append]

theorem root_bytes_correct (tx : Bool) (t : Tree) :
    rootBytes tx t = List.ofFn (root (treeHash tx) t) := by
  induction t with
  | empty =>
    change List.replicate 32 (0 : Fin 256) = List.ofFn zeroDigest
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_replicate,List.getElem_ofFn]
      rfl
  | leaf data k =>
    rw [rootBytes,root,image,leaf_digest_bytes]
  | inner children ih =>
    have same :
        (fun i => rootBytes tx (children i)) =
        (fun i => List.ofFn (root (treeHash tx) (children i))) := funext ih
    rw [rootBytes,root,image,inner_digest_bytes]
    rw [same]
    rfl

theorem state_root_bytes (t : Tree) :
    stateRootBytes t = List.ofFn (root SHAHalf.hash t) := root_bytes_correct false t

theorem tx_root_bytes (t : Tree) :
    txRootBytes t = List.ofFn (root txHash t) := root_bytes_correct true t

theorem root_bytes_length (tx : Bool) (t : Tree) :
    (rootBytes tx t).length = 32 := by rw [root_bytes_correct,List.length_ofFn]

theorem root_bytes_equal (tx : Bool) (s t : Tree) :
    rootBytes tx s = rootBytes tx t ↔ root (treeHash tx) s = root (treeHash tx) t := by
  rw [root_bytes_correct,root_bytes_correct]
  exact ⟨ofFn_unique,congrArg List.ofFn⟩

def idBytes (r : Receipt) : Blob := (SHAHalf.full (TxMap.idInput r)).take 32

def accountKeyBytes (a : Nat) : Blob := (SHAHalf.full (SHAHalf.accountInput a)).take 32

theorem id_bytes (r : Receipt) : idBytes r = List.ofFn (id r) := (id_prefix r).symm

theorem account_key_bytes (a : Nat) :
    accountKeyBytes a = List.ofFn (SHAHalf.accountKey a) := (SHAHalf.account_digest a).symm

theorem restore (k : Key) : SHAHalf.firstHalf (List.ofFn k) = k := by
  funext i
  have h : i.val < (List.ofFn k).length := by simp
  rw [SHAHalf.firstHalf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    List.getElem_ofFn]
  rfl

theorem restore_state (t : Tree) :
    SHAHalf.firstHalf (stateRootBytes t) = root SHAHalf.hash t := by
  rw [state_root_bytes,restore]

theorem restore_tx (t : Tree) : SHAHalf.firstHalf (txRootBytes t) = root txHash t := by
  rw [tx_root_bytes,restore]

end XRPL.DigestBridge

#print axioms XRPL.DigestBridge.account_collision
#print axioms XRPL.DigestBridge.transaction_leaf_collision
#print axioms XRPL.DigestBridge.state_root_binding
#print axioms XRPL.DigestBridge.transaction_path_binding
#print axioms XRPL.DigestBridge.transaction_root_binding
#print axioms XRPL.DigestBridge.root_bytes_correct
