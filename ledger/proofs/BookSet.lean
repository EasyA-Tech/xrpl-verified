import PayProof

/-! Candidate transaction SHAMap, with raw payment wires and the
    transaction-ID domain tag on leaves. No transaction metadata. -/
namespace XRPL.BookSet
open SHAMap
open PaymentPacket (Packet Valid)
open SHAHalf (hash)
open TreeInsert (insert)
open TreeUpdate (get)
open TxMap (txID raw)

def key (p : Packet) := txID hash (.paid p)
def bytes (p : Packet) := raw (.paid p)
def ids (ps : List Packet) := ps.map key

def add (t : Tree) : List Packet → Option Tree
  | [] => some t
  | p :: ps =>
    match insert t (key p) (bytes p) with
    | none => none
    | some u => add u ps

def build (ps : List Packet) := add .empty ps

def edit (p : Packet) : Mutation.Edit := .insert (key p) (bytes p)

def leafInput (data : Blob) : Blob := 84 :: 88 :: 78 :: 0 :: data

/-- Adapter for SHAMap.encode. The generic account-leaf encoding has a
    32-byte key suffix, which is absent from transaction-ID preimages. -/
def preimage : Blob → Blob
  | 77 :: 76 :: 78 :: 0 :: rest => leafInput (rest.take (rest.length - 32))
  | bs => bs

def setHash : Hash := fun bs => hash (preimage bs)

/-- Compute each digest once before reading its 32 bytes at the next level. -/
def saltBytes : Tree → Blob
  | .empty => List.replicate 32 0
  | .leaf data _ => (SHAHalf.full (leafInput data)).take 32
  | .inner children =>
      (SHAHalf.full ([77,73,78,0] ++ (List.ofFn fun i => saltBytes (children i)).flatten)).take 32

def salt (t : Tree) : Digest := SHAHalf.firstHalf (saltBytes t)

structure Certified (ps : List Packet) (t : Tree) : Prop where
  valid : ∀ p ∈ ps, Valid p
  unique : (ids ps).Nodup
  canonical : Mutation.canonical t
  get : ∀ p ∈ ps, lookup (key p) 0 t = some (bytes p)
  absent : ∀ k, k ∉ ids ps → lookup k 0 t = none

variable {ps qs : List Packet} {p q : Packet} {t u : Tree} {k : Key} {bs : Blob}

theorem add_eq (t : Tree) (ps : List Packet) :
    add t ps = Mutation.commit t (ps.map edit) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    rw [add,List.map_cons,Mutation.commit,edit,← TreeInsert.insert_eq]
    cases insert t (key p) (bytes p) with
    | none => rfl
    | some u => exact ih u

theorem add_iff (ps : List Packet) (ok : Mutation.canonical t) :
    (∃ u, add t ps = some u) ↔ (ids ps).Nodup ∧ ∀ k ∈ ids ps, get t k = none := by
  induction ps generalizing t with
  | nil => simp [ids,add]
  | cons p ps ih =>
    rw [show ids (p::ps) = key p :: ids ps from rfl,List.nodup_cons,List.forall_mem_cons]
    cases run : insert t (key p) (bytes p) with
    | none =>
      obtain ⟨_,found⟩ := (TreeInsert.duplicate_iff ..).mp run
      simp [add,run,found]
    | some next =>
      have hit := (TreeInsert.insert_iff ..).mp ⟨_,run⟩
      have ct := (TreeInsert.effects ok run).1
      simp only [add,run,ih ct,TreeInsert.fresh_tail ok run,hit]
      exact ⟨fun ⟨nd,hk,rest⟩ => ⟨⟨hk,nd⟩,trivial,rest⟩,
        fun ⟨⟨hk,nd⟩,_,rest⟩ => ⟨nd,hk,rest⟩⟩

theorem exists_iff (ps : List Packet) : (∃ t, build ps = some t) ↔ (ids ps).Nodup := by
  rw [build,add_iff ps Mutation.empty_canonical]
  exact ⟨And.left,fun nd => ⟨nd,fun _ _ => rfl⟩⟩

theorem failure (ps : List Packet) : build ps = none ↔ ¬(ids ps).Nodup := by
  rw [← exists_iff]
  cases build ps <;> simp

theorem ready (nd : (ids ps).Nodup) : Mutation.ready .empty (ps.map edit) := by
  constructor
  · simpa only [List.map_map,Function.comp_def,edit,Mutation.Edit.key,ids] using nd
  intro e he
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem permutation (perm : ps.Perm qs) : build ps = build qs := by
  by_cases nd : (ids ps).Nodup
  · obtain ⟨t,_,same⟩ := Mutation.journal_order Mutation.empty_canonical (ready nd)
    rw [build,build,add_eq,add_eq]
    exact (same _ (.refl _)).trans (same _ (perm.map edit)).symm
  have no : ¬(ids qs).Nodup := fun h => nd ((perm.symm.map key).nodup h)
  exact ((failure ps).mpr nd).trans ((failure qs).mpr no).symm

theorem certify (ok : ∀ p ∈ ps, Valid p) (done : build ps = some t) : Certified ps t := by
  have nd := (exists_iff ps).mp ⟨_,done⟩
  have start := Mutation.empty_canonical
  rw [build,add_eq] at done
  refine ⟨ok,nd,Mutation.commit_canonical start done,?_,?_⟩
  · intro p hp
    have hit := Mutation.committed_value start.1 (ready nd).1 done
      (List.mem_map_of_mem (f := edit) hp)
    simpa only [edit,Mutation.Edit.key,Mutation.Edit.value] using hit
  intro k outside
  rw [Mutation.untouched start.1 done]
  · rfl
  intro e inside same
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp inside
  apply outside
  exact List.mem_map.mpr ⟨p,mem,by simpa only [edit,Mutation.Edit.key] using same⟩

theorem unique (left : Certified ps t) (right : Certified ps u) : t = u := by
  apply Mutation.canonical_unique left.canonical right.canonical
  intro k
  by_cases hit : k ∈ ids ps
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
    exact (left.get _ hp).trans (right.get _ hp).symm
  exact (left.absent _ hit).trans (right.absent _ hit).symm

theorem build_iff (ok : ∀ p ∈ ps, Valid p) : build ps = some t ↔ Certified ps t := by
  refine ⟨certify ok,?_⟩
  intro h
  obtain ⟨u,done⟩ := (exists_iff ps).mpr h.unique
  rw [unique h (certify ok done),done]

theorem leaf_preimage (data : Blob) (k : Key) :
    preimage (encode (.leaf data k)) = leafInput data := by
  simp [encode,preimage]

theorem leaf_digest (data : Blob) (k : Key) :
    digest setHash (.leaf data k) = SHAHalf.hash (leafInput data) := by
  simp only [digest,setHash,leaf_preimage]

theorem inner_digest (children : Branch → Digest) :
    digest setHash (.inner children) =
      SHAHalf.hash ([77,73,78,0] ++ (List.ofFn fun i => List.ofFn (children i)).flatten) := rfl

theorem salt_bytes (t : Tree) : saltBytes t = List.ofFn (root setHash t) := by
  induction t with
  | empty =>
    change List.replicate 32 (0 : Fin 256) = List.ofFn zeroDigest
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_replicate,List.getElem_ofFn]
      rfl
  | leaf data k =>
    rw [root,image,leaf_digest,SHAHalf.hash_prefix,saltBytes]
  | inner children ih =>
    have same : (fun i => saltBytes (children i)) = (fun i => List.ofFn (root setHash (children i))) := funext ih
    rw [root,image,inner_digest,SHAHalf.hash_prefix,saltBytes,same]
    rfl

theorem salt_eq (t : Tree) : salt t = root setHash t := by
  rw [salt,salt_bytes,DigestBridge.restore]

theorem salt_empty : salt .empty = zeroDigest := by rw [salt_eq]; rfl

theorem salt_leaf (p : Packet) (k : Key) : salt (.leaf (bytes p) k) = key p := by
  rw [salt_eq,root,image,leaf_digest]
  rfl

theorem salt_inner (c : Branch → Tree) :
    salt (.inner c) =
      SHAHalf.hash ([77,73,78,0] ++ (List.ofFn fun i => List.ofFn (salt (c i))).flatten) := by
  simp only [salt_eq]
  rfl

theorem perm_salt (perm : ps.Perm qs) (left : build ps = some t) (right : build qs = some u) :
    salt t = salt u :=
  congrArg salt (Option.some.inj (left.symm.trans ((permutation perm).trans right)))

theorem preimage_bytes (v : Valid p) :
    (leafInput (bytes p)).map Fin.val = [84,88,78,0] ++ PaymentPacket.encode p :=
  TxMap.id_preimage (r := .paid p) v

theorem key_bytes (p : Packet) :
    List.ofFn (key p) = (SHAHalf.full (leafInput (bytes p))).take 32 :=
  SHAHalf.hash_prefix (leafInput (bytes p))

theorem lookup_iff (cert : Certified ps t) : lookup k 0 t = some bs ↔
    ∃ p ∈ ps, key p = k ∧ bytes p = bs := by
  constructor
  · intro hit
    by_cases found : k ∈ ids ps
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp found
      exact ⟨p,hp,rfl,Option.some.inj ((cert.get _ hp).symm.trans hit)⟩
    rw [cert.absent k found] at hit
    contradiction
  rintro ⟨_,hp,rfl,rfl⟩
  exact cert.get _ hp

theorem bound (cert : Certified ps t) (hit : lookup k 0 t = some bs) :
    SHAHalf.hash (leafInput bs) = k := by
  obtain ⟨p,_,rfl,rfl⟩ := (lookup_iff cert).mp hit
  rfl

theorem contents (cert : Certified ps t) (mem : p ∈ ps) :
    (get t (key p)).map (List.map Fin.val) = some (PaymentPacket.encode p) ∧
    verifyProofPath setHash (key p) (salt t) (AccountJournal.proofFor setHash t (key p)) =
      some (bytes p) := by
  constructor
  · rw [TreeUpdate.get_eq,cert.get _ mem]
    change some ((bytes p).map Fin.val) = _
    exact congrArg some (TxMap.raw_exact (r := .paid p) (cert.valid _ mem)).1
  rw [salt_eq]
  exact (SHAMap.complete ..).trans (cert.get _ mem)

theorem singleton (p : Packet) :
    build [p] = some (TreeUpdate.singleton (key p) (bytes p)) := rfl

theorem single_salt (p : Packet) :
    salt (TreeUpdate.singleton (key p) (bytes p)) =
      SHAHalf.hash ([77,73,78,0] ++ (List.ofFn (fun i : Branch =>
        List.ofFn (if i = selectBranch (key p) 0 then key p else zeroDigest))).flatten) := by
  rw [TreeUpdate.singleton,salt_inner]
  have split (i : Branch) :
      salt (if i = selectBranch (key p) 0 then Tree.leaf (bytes p) (key p) else .empty) =
        (if i = selectBranch (key p) 0 then key p else zeroDigest) := by
    split
    · exact salt_leaf ..
    exact salt_empty
  simp only [split]

end XRPL.BookSet
