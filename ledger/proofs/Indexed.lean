import Metadata

/-! Ordinary transaction indices for a closed ledger starting at count zero.
The affected-node bytes and result labels remain external inputs. -/
namespace XRPL.Indexed
open SHAMap Pipeline Settlement

def Order (m : TxMap.Meta) (rs : List Receipt) : Prop :=
  ∀ (i : Nat) r, rs[i]? = some r → i < 2^32 ∧
    ∃ code nodes, code < 256 ∧ m r = Metadata.encode i code nodes

def Allowed : Receipt → Nat → Prop
  | .paid _, code => code = 0
  | .charged _ _, code => code = 104 ∨ code = 139 ∨ code = 145 ∨ code = 147

structure Inputs (rs : List Receipt) (result : Receipt → Nat) (nodes : TxMap.Meta) : Prop where
  count : rs.length ≤ 2^32
  codes : ∀ r ∈ rs, Allowed r (result r)
  sizes : ∀ r ∈ rs, (nodes r).length ≤ 918733

/-- Index by signed packet. The lookup is only used for actual receipts. -/
def position (r : Receipt) : List Receipt → Nat
  | [] => 0
  | c::cs => if packet c = packet r then 0 else position r cs + 1

def metadata (rs : List Receipt) (result : Receipt → Nat) (nodes : TxMap.Meta) : TxMap.Meta :=
  fun r => Metadata.encode (position r rs) (result r) (nodes r)

variable {e : Policy} {s u : State} {rs qs : List Receipt} {r q : Receipt}
    {i j : Nat} {m n nodes : TxMap.Meta} {result : Receipt → Nat}

theorem same_index (a : Order m rs) (b : Order n qs) (left : rs[i]? = some r)
    (right : qs[j]? = some q) (eq : m r = n q) : i = j := by
  obtain ⟨hi,x,xs,hx,h1⟩ := a i r left
  obtain ⟨hj,y,ys,hy,h2⟩ := b j q right
  exact (Metadata.injective hi hj hx hy (h1.symm.trans (eq.trans h2))).1

theorem code_byte {code : Nat} (h : Allowed r code) : code < 256 := by
  cases r <;> simp only [Allowed] at h <;> omega

theorem distinct_packets (wires : (rs.map wire).Nodup) : (rs.map packet).Nodup := by
  induction rs with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp wires
    refine List.nodup_cons.mpr ⟨?_,ih rest⟩
    intro hit
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    exact fresh (List.mem_map.mpr ⟨q,hq,congrArg PaymentPacket.encode eq⟩)

theorem position_exact (nd : (rs.map packet).Nodup) (hit : rs[i]? = some r) :
    position r rs = i := by
  induction rs generalizing i with
  | nil => simp at hit
  | cons c cs ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hit
      simp [position]
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have ne : packet c ≠ packet r := by
        intro eq
        apply fresh
        exact List.mem_map.mpr ⟨r,List.mem_of_getElem? hit,eq.symm⟩
      rw [position,if_neg ne,ih tail hit]

theorem indexed_entry (nd : (rs.map packet).Nodup) (data : Inputs rs result nodes)
    (hit : rs[i]? = some r) :
    i < 2^32 ∧ Allowed r (result r) ∧ (metadata rs result nodes r).length ≤ 918744 ∧
    metadata rs result nodes r = Metadata.encode i (result r) (nodes r) ∧
    Metadata.decode (metadata rs result nodes r) = some (i,result r,nodes r) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  have bound := Nat.lt_of_lt_of_le lt data.count
  have mem := List.mem_of_getElem? hit
  have label := data.codes r mem
  rw [metadata,position_exact nd hit]
  exact ⟨bound,label,(Metadata.size_iff ..).mpr (data.sizes r mem),rfl,
    Metadata.roundtrip i _ _ bound (code_byte label)⟩

theorem ordered_entries (nd : (rs.map packet).Nodup) (data : Inputs rs result nodes) :
    Order (metadata rs result nodes) rs ∧ TxMap.Sized (metadata rs result nodes) rs := by
  constructor
  · intro i r hit
    obtain ⟨lt,label,_,eq,_⟩ := indexed_entry nd data hit
    exact ⟨lt,_,_,code_byte label,eq⟩
  · intro r mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    exact (indexed_entry nd data hit).2.2.1

theorem chain_metadata (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (data : Inputs rs result nodes) :
    Order (metadata rs result nodes) rs ∧ TxMap.Sized (metadata rs result nodes) rs :=
  ordered_entries (distinct_packets (unique_wire codec ok chain)) data


/-- The sentinel for invalid envelopes exceeds every admissible index. -/
def ordinal (m : TxMap.Meta) (r : Receipt) : Nat :=
  ((Metadata.decode (m r)).map Prod.fst).getD (2^32)

theorem ordinal_exact (order : Order m rs) (hit : rs[i]? = some r) : ordinal m r = i := by
  obtain ⟨bound,c,v,label,eq⟩ := order i r hit
  simp [ordinal,eq,Metadata.roundtrip _ _ _ bound label]

theorem contiguous (order : Order m rs) : rs.map (ordinal m) = List.range rs.length := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_range h₂,List.getElem_map]
  exact ordinal_exact order (List.getElem?_eq_getElem (by simpa using h₁))

theorem unique_indices (order : Order m rs) : (rs.map (ordinal m)).Nodup := by
  rw [contiguous order]
  exact List.nodup_range

theorem byte_uniqueness (order : Order m rs) (hr : r ∈ rs) (hq : q ∈ rs)
    (equal : m r = m q) : r = q := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  obtain rfl := same_index order order hi hj equal
  exact Option.some.inj (hi.symm.trans hj)

/-- The count at insertion is the number of preceding committed transactions. -/
theorem count_at_insert (order : Order m rs) (hit : rs[i]? = some r) :
    ordinal m r = (rs.take i).length ∧ (rs.take i).length < 2^32 := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.length_take_of_le (Nat.le_of_lt lt),ordinal_exact order hit]
  exact ⟨rfl,(order _ _ hit).1⟩

theorem decoded_unique (nd : (rs.map packet).Nodup) (data : Inputs rs result nodes)
    (hr : r ∈ rs) (code : Nat) (entries : Blob) :
    Metadata.decode (metadata rs result nodes r) = some (i,code,entries) ↔
      rs[i]? = some r ∧ result r = code ∧ nodes r = entries := by
  constructor
  · intro eq
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    have original := (indexed_entry nd data hj).2.2.2.2
    obtain ⟨rfl,labels⟩ := Prod.mk.inj (Option.some.inj (original.symm.trans eq))
    exact ⟨hj,Prod.mk.inj labels⟩
  · rintro ⟨hit,rfl,rfl⟩
    exact (indexed_entry nd data hit).2.2.2.2

theorem indexed_map {h : Hash} (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (data : Inputs rs result nodes) (ids : TxMap.IDs h rs) :
    ∃ t, TxMap.Built h (metadata rs result nodes) rs t ∧
      Order (metadata rs result nodes) rs ∧
      ∀ (i : Nat) r, rs[i]? = some r →
        Metadata.decode (metadata rs result nodes r) = some (i,result r,nodes r) ∧
        verifyProofPath (TxMap.txHash h) (TxMap.txID h r) (root (TxMap.txHash h) t)
          (AccountJournal.proofFor (TxMap.txHash h) t (TxMap.txID h r)) =
          some (TxMap.frame (TxMap.raw r) ++
            TxMap.frame (Metadata.encode i (result r) (nodes r))) := by
  obtain ⟨order,fit⟩ := chain_metadata codec ok chain data
  obtain ⟨t,built⟩ := TxMap.build_chain codec ok chain fit ids
  refine ⟨t,built,order,?_⟩
  intro i r hit
  obtain ⟨_,_,_,eq,decode⟩ := indexed_entry (distinct_packets (unique_wire codec ok chain)) data hit
  refine ⟨decode,?_⟩
  rw [built.proof _ (List.mem_of_getElem? hit),TxMap.payload,eq]


end XRPL.Indexed

#print axioms XRPL.Indexed.chain_metadata
#print axioms XRPL.Indexed.indexed_map
#print axioms XRPL.Indexed.unique_indices
