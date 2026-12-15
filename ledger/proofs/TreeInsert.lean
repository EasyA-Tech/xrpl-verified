import TreeUpdate

/-! Executable insertions and construction of the transaction map. -/
namespace XRPL.TreeInsert
open SHAMap
open TreeUpdate (sameKey sameKey_iff singleton splitKeys splitKeys_eq get get_eq)

/-- Follow one path, returning the visible old value and a candidate tree.
    The public insertion discards the candidate whenever the key exists. -/
def place (k : Key) (bs : Blob) (d : Nat) : Tree → Option Blob × Tree
  | .empty => (none, if d = 0 then singleton k bs else .leaf bs k)
  | .leaf old l =>
    if sameKey k l then (some old,.leaf bs k)
    else (none,splitKeys k bs l old d (64 - d))
  | .inner c =>
    let i := selectBranch k d
    let (old,next) := place k bs (d+1) (c i)
    (if d < 64 then old else none, .inner fun j => if j = i then next else c j)

def insert (t : Tree) (k : Key) (bs : Blob) : Option Tree :=
  let (old,next) := place k bs 0 t
  if old.isNone then some next else none

def addAll (h : Hash) (m : TxMap.Meta) (t : Tree) : List Settlement.Receipt → Option Tree
  | [] => some t
  | r :: rs =>
    match insert t (TxMap.txID h r) (TxMap.payload m r) with
    | none => none
    | some next => addAll h m next rs

def build (h : Hash) (m : TxMap.Meta) (rs : List Settlement.Receipt) : Option Tree :=
  addAll h m .empty rs

theorem place_eq (k : Key) (bs : Blob) (d : Nat) (t : Tree) :
    place k bs d t = (lookup k d t,Mutation.assign k (some bs) d t) := by
  induction t generalizing d with
  | empty =>
    by_cases top : d = 0
    · subst d
      rfl
    · simp [place,lookup,Mutation.assign,Mutation.fresh,top]
  | leaf old l =>
    by_cases eq : k = l
    · subst l
      simp [place,sameKey_iff,Mutation.assign,lookup]
    · simp [place,sameKey_iff,eq,Ne.symm eq,Mutation.assign,lookup,splitKeys_eq]
  | inner c ih =>
    rw [place,ih,lookup,Mutation.assign]
    rfl

theorem insert_eq (t : Tree) (k : Key) (bs : Blob) :
    insert t k bs = Mutation.applyEdit t (.insert k bs) := by
  rw [insert,place_eq]
  rfl

theorem addAll_eq (h : Hash) (m : TxMap.Meta) (t : Tree) (rs : List Settlement.Receipt) :
    addAll h m t rs = Mutation.commit t (rs.map (TxMap.insert h m)) := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [addAll,List.map_cons,Mutation.commit,TxMap.insert,← insert_eq]
    cases insert t (TxMap.txID h r) (TxMap.payload m r) with
    | none => rfl
    | some u => exact ih u

theorem build_eq (h : Hash) (m : TxMap.Meta) (rs : List Settlement.Receipt) :
    build h m rs = TxMap.build h m rs :=
  addAll_eq h m .empty rs

theorem insert_iff (t : Tree) (k : Key) (bs : Blob) :
    (∃ u, insert t k bs = some u) ↔ get t k = none := by
  simp only [insert_eq,get_eq,Mutation.insert_iff]

theorem duplicate_iff (t : Tree) (k : Key) (bs : Blob) :
    insert t k bs = none ↔ ∃ old, get t k = some old := by
  rw [get_eq,insert,place_eq]
  cases lookup k 0 t <;> simp

theorem effects {t u : Tree} {k : Key} {bs : Blob}
    (ok : Mutation.canonical t) (run : insert t k bs = some u) :
    Mutation.canonical u ∧ get u k = some bs ∧
      ∀ q, q ≠ k → get u q = get t q := by
  rw [insert_eq] at run
  obtain ⟨_,hit,unchanged⟩ := Mutation.edit_correct ok.1 run
  have done : Mutation.commit t [.insert k bs] = some u := by
    simp [Mutation.commit,run]
  exact ⟨Mutation.commit_canonical ok done,(get_eq u k).trans hit,
    fun q ne => by rw [get_eq,get_eq]; exact unchanged q ne⟩

open Settlement (Receipt)
open TxMap (txID payload)

theorem fresh_tail {t u : Tree} {k : Key} {bs : Blob}
    (ok : Mutation.canonical t) (run : insert t k bs = some u) (ids : List Key) :
    (∀ q ∈ ids, get u q = none) ↔
      k ∉ ids ∧ ∀ q ∈ ids, get t q = none := by
  obtain ⟨_,hit,unchanged⟩ := effects ok run
  constructor
  · intro fresh
    have absent : k ∉ ids := by
      intro mem
      have bad := fresh k mem
      rw [hit] at bad
      contradiction
    refine ⟨absent,fun q hq => ?_⟩
    have ne : q ≠ k := fun eq => absent (eq ▸ hq)
    exact (unchanged q ne).symm.trans (fresh q hq)
  · rintro ⟨absent,fresh⟩ q hq
    have ne : q ≠ k := fun eq => absent (eq ▸ hq)
    exact (unchanged q ne).trans (fresh q hq)

theorem addAll_iff (h : Hash) (m : TxMap.Meta) (t : Tree)
    (rs : List Receipt) (ok : Mutation.canonical t) :
    (∃ u, addAll h m t rs = some u) ↔
      (rs.map (txID h)).Nodup ∧ ∀ k ∈ rs.map (txID h), get t k = none := by
  induction rs generalizing t with
  | nil => simp [addAll]
  | cons r rs ih =>
    rw [List.map_cons,List.nodup_cons,List.forall_mem_cons]
    cases run : insert t (txID h r) (payload m r) with
    | none =>
      obtain ⟨old,hit⟩ := (duplicate_iff ..).mp run
      simp [addAll,run,hit]
    | some next =>
      have hit := (insert_iff ..).mp ⟨next,run⟩
      have ct := (effects ok run).1
      simp only [addAll,run,ih next ct,fresh_tail ok run,hit]
      exact ⟨fun ⟨nd,hk,rest⟩ => ⟨⟨hk,nd⟩,trivial,rest⟩,
        fun ⟨⟨hk,nd⟩,_,rest⟩ => ⟨nd,hk,rest⟩⟩

theorem build_iff (h : Hash) (m : TxMap.Meta) (rs : List Receipt) :
    (∃ t, build h m rs = some t) ↔ (rs.map (txID h)).Nodup := by
  rw [build,addAll_iff h m _ rs Mutation.empty_canonical]
  exact ⟨And.left,fun nd => ⟨nd,fun _ _ => rfl⟩⟩

theorem build_failure (h : Hash) (m : TxMap.Meta) (rs : List Receipt) :
    build h m rs = none ↔ ¬(rs.map (txID h)).Nodup := by
  rw [← build_iff h m]
  cases build h m rs <;> simp

theorem permutation (h : Hash) (m : TxMap.Meta) {rs qs : List Receipt}
    (perm : rs.Perm qs) : build h m rs = build h m qs := by
  by_cases nd : (rs.map (txID h)).Nodup
  · obtain ⟨t,_,same⟩ := Mutation.journal_order Mutation.empty_canonical
      (TxMap.insertion_ready m nd)
    rw [build_eq,build_eq]
    exact (same _ (.refl _)).trans (same _ (perm.map _)).symm
  · have no : ¬(qs.map (txID h)).Nodup := fun other =>
      nd ((perm.map _).symm.nodup other)
    exact ((build_failure ..).mpr nd).trans ((build_failure ..).mpr no).symm

theorem build_effects {h : Hash} {m : TxMap.Meta} {rs : List Receipt} {t : Tree}
    (done : build h m rs = some t) :
    Mutation.canonical t ∧
    (∀ r ∈ rs, get t (txID h r) = some (payload m r)) ∧
    (∀ k, k ∉ rs.map (txID h) → get t k = none) := by
  have ready := TxMap.insertion_ready m ((build_iff ..).mp ⟨t,done⟩)
  rw [build_eq] at done
  have initial := Mutation.empty_canonical
  refine ⟨Mutation.commit_canonical initial done,?_,?_⟩
  · intro r mem
    rw [get_eq]
    exact Mutation.committed_value initial.1 ready.1 done
      (List.mem_map_of_mem (f := TxMap.insert h m) mem)
  · intro k outside
    rw [get_eq,Mutation.untouched initial.1 done]
    · rfl
    intro edit inside equal
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inside
    exact outside (List.mem_map.mpr ⟨r,hr,equal⟩)

theorem built_of_valid {h : Hash} {m : TxMap.Meta} {rs : List Receipt} {t : Tree}
    (done : build h m rs = some t) (fit : TxMap.Sized m rs)
    (valid : ∀ r ∈ rs, PaymentPacket.Valid (Settlement.packet r)) :
    TxMap.Built h m rs t := by
  obtain ⟨ok,hit,miss⟩ := build_effects done
  simp only [get_eq] at hit miss
  exact ⟨(build_eq ..).symm.trans done,ok,hit,miss,
    fun r hr => (SHAMap.complete ..).trans (hit r hr),fit,
    (build_iff ..).mp ⟨t,done⟩,valid⟩

theorem repeated_id (h : Hash) (m : TxMap.Meta) (r q : Receipt)
    (left middle right : List Receipt) (same : txID h r = txID h q) :
    build h m (left ++ r :: (middle ++ q :: right)) = none := by
  rw [build_failure,List.map_append]
  intro nd
  have tail : ((r :: (middle ++ q :: right)).map (txID h)).Nodup := (List.pairwise_append.mp nd).2.1
  rw [List.map_cons,List.nodup_cons] at tail
  exact tail.1 (by simp [same])

#print axioms insert_eq
#print axioms build_eq
#print axioms duplicate_iff
#print axioms addAll_iff
#print axioms build_iff
#print axioms build_failure
#print axioms permutation
#print axioms build_effects
#print axioms built_of_valid
#print axioms repeated_id

end XRPL.TreeInsert
