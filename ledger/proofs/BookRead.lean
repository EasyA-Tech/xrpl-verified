import BookTx

/-! Recover transaction bytes, metadata and recorded order from a completed
    transaction tree. Fee-only receipts need not expose the actual charge
    as a standalone wire field. -/
namespace XRPL.BookRead
open SHAMap
open BookTx (ids receipts payload Certified Entry)
open TxMap (frame txID txHash)
open Record (Mark labels)
open Settlement (wire packet)
open SHAHalf (hash)

structure Seen where
  payment : PaymentPacket.Packet
  index : Nat
  code : Nat
  body : Blob

def visible (i : Nat) (m : Mark) : Seen := ⟨packet m.receipt,i,m.code,m.body⟩

def encode (s : Seen) :=
  frame (TxMap.bytes (PaymentPacket.encode s.payment)) ++
    frame (Metadata.encode s.index s.code s.body)

def Good (s : Seen) :=
  PaymentPacket.Valid s.payment ∧ s.index < 2^32 ∧ s.code < 256 ∧ s.body.length ≤ 918733

def peel (bs : Blob) : Option (Blob × Blob) := do
  let (n,tail) ← Codec.readVL (bs.map Fin.val)
  let data := TxMap.bytes tail
  if n ≤ data.length then some (data.take n,data.drop n) else none

def decode (bs : Blob) : Option Seen := do
  let (tx,rest) ← peel bs
  let (meta,[]) ← peel rest | none
  let p ← PaymentPacket.decode (tx.map Fin.val)
  let (i,c,a) ← Metadata.decode meta
  some ⟨p,i,c,a⟩

variable {bs a b : Blob} {s : Seen} {ms ns : List Mark} {m : Mark}
  {t u : Tree} {d : Digest} {i : Nat} {k : Key}

theorem peel_frame (a b : Blob) (fit : a.length ≤ 918744) :
    peel (frame a ++ b) = some (a,b) := by
  simp only [peel,frame,List.map_append,TxMap.bytes_exact (Codec.vl_wellformed _ fit).1,
    List.append_assoc,Codec.vl_roundtrip a.length fit,Option.bind_eq_bind,Option.some_bind]
  change (if a.length ≤ (TxMap.bytes (a.map Fin.val ++ b.map Fin.val)).length then _
    else none) = _
  rw [← List.map_append,Metadata.bytes_values,if_pos (by simp),List.take_left,List.drop_left]

theorem peel_iff : peel bs = some (a,b) ↔ a.length ≤ 918744 ∧ bs = frame a ++ b := by
  refine ⟨?_,fun ⟨fit,eq⟩ => eq.symm ▸ peel_frame a b fit⟩
  intro hit
  obtain ⟨⟨n,tail⟩,hdr,hit⟩ := Option.bind_eq_some.mp hit
  dsimp only at hit
  split at hit
  · rename_i fit
    cases Option.some.inj hit
    have len := List.length_take_of_le fit
    obtain ⟨bound,all⟩ := Codec.vl_canonical hdr
    have shape := congrArg TxMap.bytes all
    rw [Metadata.bytes_values] at shape
    rw [len,frame,len,List.append_assoc,List.take_append_drop]
    exact ⟨bound,by simpa only [TxMap.bytes,List.map_append] using shape⟩
  contradiction

theorem decode_encode (valid : Good s) : decode (encode s) = some s := by
  obtain ⟨tx,hi,hc,body⟩ := valid
  have exactTx := TxMap.raw_exact (r := .paid s.payment) tx
  have size := (Metadata.size_iff s.index s.code s.body).mpr body
  have last : peel (frame (Metadata.encode s.index s.code s.body)) =
      some (Metadata.encode s.index s.code s.body,[]) := by
    exact peel_iff.mpr ⟨size,by simp⟩
  change (TxMap.bytes (PaymentPacket.encode s.payment)).map Fin.val =
    PaymentPacket.encode s.payment ∧
      (TxMap.bytes (PaymentPacket.encode s.payment)).length ≤ 918744 at exactTx
  simp only [decode,encode,peel_frame _ _ exactTx.2,Option.bind_eq_bind,Option.some_bind,
    last,exactTx.1,PaymentPacket.decode_encode tx,Metadata.roundtrip _ _ _ hi hc]

theorem decode_iff : decode bs = some s ↔ Good s ∧ bs = encode s := by
  refine ⟨?_,fun ⟨ok,eq⟩ => eq.symm ▸ decode_encode ok⟩
  intro hit
  obtain ⟨⟨a,tail⟩,first,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨⟨meta,rest⟩,second,hit⟩ := Option.bind_eq_some.mp hit
  cases rest with
  | cons => contradiction
  | nil =>
    obtain ⟨p,tx,⟨i,c,body⟩,md,eq⟩ := by
      simpa only [Option.bind_eq_bind,Option.bind_eq_some] using hit
    cases Option.some.inj eq
    obtain ⟨pv,wireEq⟩ := (PaymentPacket.decode_iff ..).mp tx
    obtain ⟨hi,hc,rfl⟩ := (Metadata.decode_iff ..).mp md
    obtain ⟨fit,rfl⟩ := peel_iff.mp second
    refine ⟨⟨pv,hi,hc,(Metadata.size_iff ..).mp fit⟩,?_⟩
    simp only [encode,← wireEq,Metadata.bytes_values]
    simpa using (peel_iff.mp first).2

def read (t : Tree) (k : Key) := (TreeUpdate.get t k).bind decode

theorem good (e : Entry ms t d i m) : Good (visible i m) :=
  ⟨e.valid,e.bound,Indexed.code_byte e.good.1,e.good.2⟩

theorem packed (i : Nat) (m : Mark) : payload i m = encode (visible i m) := rfl

theorem read_entry (e : Entry ms t d i m) :
    read t (txID hash m.receipt) = some (visible i m) := by
  rw [read,TreeUpdate.get_eq,e.lookup,Option.some_bind,packed]
  exact decode_encode (good e)

theorem read_proof (e : Entry ms t d i m) :
    (verifyProofPath (txHash hash) (txID hash m.receipt) d
      (AccountJournal.proofFor (txHash hash) t (txID hash m.receipt))).bind decode =
    some (visible i m) := by
  rw [e.proof,Option.some_bind,packed]
  exact decode_encode (good e)

theorem read_iff (cert : Certified ms t) :
    read t k = some s ↔
      ∃ m, ms[s.index]? = some m ∧ txID hash m.receipt = k ∧ s = visible s.index m := by
  constructor
  · intro h
    have hit := h
    rw [read,TreeUpdate.get_eq] at hit
    obtain ⟨a,seen,_⟩ := Option.bind_eq_some.mp hit
    obtain ⟨r,hr,rfl,_⟩ := (TxMap.lookup_iff cert.built _ _).mp seen
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
    have eq := Option.some.inj (h.symm.trans (read_entry (cert.entry i m hi)))
    subst s
    exact ⟨m,hi,rfl,rfl⟩
  rintro ⟨m,hm,rfl,eq⟩
  exact (read_entry (cert.entry s.index m hm)).trans (congrArg some eq.symm)

def byIndex (t : Tree) (ks : List Key) (i : Nat) :=
  (ks.filterMap (read t)).find? (fun s => s.index == i)

/-- The supplied ledger keys can be in arbitrary order. Missing ordinals
    remain explicit. For a permutation of the committed keys none are missing. -/
def ordered (t : Tree) (ks : List Key) :=
  (List.range ks.length).map (byIndex t ks)

def expected (ms : List Mark) := ms.zipIdx.map (fun mi => some (visible mi.2 mi.1))

theorem at_index {ks : List Key} (cert : Certified ms t)
    (all : ∀ k ∈ ids ms, k ∈ ks) (hit : ms[i]? = some m) :
    byIndex t ks i = some (visible i m) := by
  unfold byIndex
  cases see : (ks.filterMap (read t)).find? (fun s => s.index == i) with
  | none =>
    have inside := List.mem_of_getElem? (BookTx.receipt_at hit)
    have hk : txID hash m.receipt ∈ ids ms := List.mem_map_of_mem inside
    have got := read_entry (cert.entry i m hit)
    have member := List.mem_filterMap.mpr ⟨_,all _ hk,got⟩
    exact ((List.find?_eq_none.mp see) _ member (beq_self_eq_true i)).elim
  | some z =>
    have e := List.find?_some see
    have eq : z.index = i := eq_of_beq e
    obtain ⟨_,_,seen⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some see)
    obtain ⟨n,hn,_,shape⟩ := (read_iff cert).mp seen
    rw [eq] at hn shape
    obtain rfl := Option.some.inj (hn.symm.trans hit)
    exact congrArg some shape

theorem order_exact {ks : List Key} (cert : Certified ms t) (perm : ks.Perm (ids ms)) :
    ordered t ks = expected ms := by
  have count : ks.length = ms.length := by
    simpa only [ids,receipts,List.length_map] using perm.length_eq
  apply List.ext_getElem (by simp [ordered,expected,count])
  intro i _ hi
  have fit : i < ms.length := by simpa [expected] using hi
  simp only [ordered,expected,List.getElem_map,List.getElem_range,List.getElem_zipIdx,Nat.zero_add]
  exact at_index cert (fun _ hk => perm.mem_iff.mpr hk) (List.getElem?_eq_getElem fit)

end XRPL.BookRead
