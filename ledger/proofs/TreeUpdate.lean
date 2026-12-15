import RootCodec

/-! Executable branch traversal and existing-key replacement in a SHAMap.
    Structural agreement with Mutation, including failed edits. -/
namespace XRPL.TreeUpdate
open SHAMap

def sameKey (a b : Key) : Bool := List.ofFn a == List.ofFn b

def seek (k : Key) (depth : Nat) : Tree → Option Blob
  | .empty => none
  | .leaf data l => if sameKey l k then some data else none
  | .inner c =>
    if depth < 64 then seek k (depth+1) (c (selectBranch k depth)) else none

def get (t : Tree) (k : Key) : Option Blob := seek k 0 t

def patch (k : Key) (data : Blob) (depth : Nat) : Tree → Option Tree
  | .empty => none
  | .leaf _ l => if sameKey l k then some (.leaf data k) else none
  | .inner c =>
    if depth < 64 then
      let i := selectBranch k depth
      (patch k data (depth+1) (c i)).map fun next =>
        .inner (fun j => if j = i then next else c j)
    else none

def update (t : Tree) (k : Key) (bs : Blob) : Option Tree := patch k bs 0 t

def updateTwo (t : Tree) (k : Key) (x : Blob) (l : Key) (y : Blob) : Option Tree :=
  (update t k x).bind fun u => update u l y

def singleton (k : Key) (bs : Blob) : Tree :=
  .inner fun i => if i = selectBranch k 0 then .leaf bs k else .empty

def getRow (t : Tree) (k : Key) : Option RootCodec.Row := (get t k).bind RootCodec.decode

def updateRow (t : Tree) (k : Key) (r : RootCodec.Row) : Option Tree :=
  if RootCodec.bounds r then update t k (RootCodec.encode r) else none

theorem sameKey_iff (a b : Key) : sameKey a b = true ↔ a = b := by
  rw [sameKey,beq_iff_eq]
  exact ⟨fun h => ofFn_unique h,fun h => congrArg List.ofFn h⟩

theorem seek_eq (k : Key) (depth : Nat) (t : Tree) : seek k depth t = lookup k depth t := by
  induction t generalizing depth with
  | empty => rfl
  | leaf data l => by_cases h : l = k <;> simp [seek,lookup,sameKey_iff,h]
  | inner c ih => simp [seek,lookup,ih]

theorem get_eq (t : Tree) (k : Key) : get t k = lookup k 0 t :=
  seek_eq _ _ _

theorem patch_eq (k : Key) (data : Blob) (depth : Nat) (t : Tree) :
    patch k data depth t =
      if (lookup k depth t).isSome then some (Mutation.assign k (some data) depth t)
      else none := by
  induction t generalizing depth with
  | empty => rfl
  | leaf old l =>
    by_cases eq : l = k
    · subst l
      simp [patch,lookup,sameKey_iff,Mutation.assign]
    · simp [patch,lookup,sameKey_iff,eq]
  | inner c ih =>
    by_cases next : depth < 64
    · rw [patch,lookup,if_pos next,if_pos next]
      dsimp only
      rw [ih]
      split
      · simp only [Option.map_some,Mutation.assign,Option.isNone_some,
          Bool.false_eq_true,if_false,Mutation.replace]
        rfl
      · rfl
    · simp [patch,lookup,next]

theorem update_apply (t : Tree) (k : Key) (bs : Blob) :
    update t k bs = Mutation.applyEdit t (.update k bs) := by
  rw [update,patch_eq]
  rfl

theorem update_eq (t : Tree) (k : Key) (bs : Blob) :
    update t k bs = Mutation.commit t [.update k bs] := by
  simp only [update_apply,Mutation.commit]
  cases Mutation.applyEdit t (.update k bs) <;> rfl

theorem updateTwo_eq (t : Tree) (k : Key) (x : Blob) (l : Key) (y : Blob) :
    updateTwo t k x l y = Mutation.commit t [.update k x,.update l y] := by
  rw [updateTwo,update_apply,Mutation.commit]
  exact congrArg (Option.bind (Mutation.applyEdit t (.update k x)))
    (funext fun u => update_eq u l y)

theorem singleton_eq (k : Key) (bs : Blob) :
    some (singleton k bs) = Mutation.commit .empty [.insert k bs] := by
  rfl

/-- Split two keys at the first unequal nibble. For different keys and
    the full 64 nibbles of fuel, the exhaustion branch is unreachable. -/
def splitKeys (a : Key) (x : Blob) (b : Key) (y : Blob) (d : Nat) : Nat → Tree
  | 0 => .empty
  | fuel+1 =>
    let i := selectBranch a d
    let j := selectBranch b d
    if i = j then
      .inner fun z => if z = i then splitKeys a x b y (d+1) fuel else .empty
    else
      .inner fun z => if z = i then .leaf x a else if z = j then .leaf y b else .empty

def pair (k : Key) (x : Blob) (l : Key) (y : Blob) : Tree := splitKeys l y k x 0 64

theorem splitKeys_eq (a : Key) (x : Blob) (b : Key) (y : Blob) (d fuel : Nat) :
    splitKeys a x b y d fuel = Mutation.fork a x b y d fuel := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [splitKeys,Mutation.fork]
    simp only [ih,Mutation.slots]
    rfl

theorem singleton_get (k : Key) (x : Blob) (q : Key) :
    get (singleton k x) q = if sameKey k q then some x else none := by
  rw [get_eq]
  change lookup q 0 (Mutation.fresh 0 k x) = _
  rw [(Mutation.fresh_correct (P := Mutation.top) (k := k) True.intro 0 x).2 q]
  by_cases eq : k = q <;> simp [eq,sameKey_iff]

theorem assign_pair {k l : Key} (ne : k ≠ l) (x y : Blob) :
    Mutation.assign l (some y) 0 (singleton k x) = pair k x l y := by
  rw [pair,splitKeys_eq,singleton,Mutation.assign,Mutation.fork]
  by_cases shared : selectBranch l 0 = selectBranch k 0
  · simp only [Mutation.replace,shared,if_true,Mutation.assign,Ne.symm ne,if_false,
      Option.isNone_some,Bool.false_eq_true]
    apply congrArg Tree.inner
    funext i
    by_cases eq : i = selectBranch k 0 <;> simp [Mutation.slots,Mutation.replace,eq]
  · simp only [Mutation.replace,shared,if_false,Mutation.assign,Mutation.fresh,
      Option.isNone_some,Bool.false_eq_true]
    rfl

theorem pair_eq {k l : Key} (ne : k ≠ l) (x y : Blob) :
    some (pair k x l y) = Mutation.commit .empty [.insert k x,.insert l y] := by
  have miss := singleton_get k x l
  simp [get_eq,sameKey_iff,ne] at miss
  have next : Mutation.applyEdit (singleton k x) (.insert l y) = some (pair k x l y) :=
    Mutation.apply_iff.mpr ⟨by simp [Mutation.Edit.enabled,Mutation.Edit.key,miss],
      (assign_pair ne x y).symm⟩
  rw [Mutation.commit]
  change _ = (some (singleton k x)).bind (fun t => Mutation.commit t [.insert l y])
  simp [Mutation.commit,next]

theorem pair_ok {k l : Key} (ne : k ≠ l) (x y : Blob) :
    Mutation.canonical (pair k x l y) ∧
    get (pair k x l y) k = some x ∧ get (pair k x l y) l = some y := by
  obtain ⟨t,ct,done,_,left,right⟩ := Mutation.two_keys ne x y
  rw [get_eq,get_eq,Option.some.inj ((pair_eq ne x y).trans done)]
  exact ⟨ct,left,right⟩

theorem getRow_iff {t : Tree} {k : Key} {r : RootCodec.Row} :
    getRow t k = some r ↔ RootCodec.Valid r ∧ lookup k 0 t = some (RootCodec.encode r) := by
  rw [getRow,get_eq]
  constructor
  · intro run
    obtain ⟨bs,read,decode⟩ := Option.bind_eq_some.mp run
    obtain ⟨valid,rfl⟩ := RootCodec.decode_iff.mp decode
    exact ⟨valid,read⟩
  · rintro ⟨valid,read⟩
    exact Option.bind_eq_some.mpr ⟨_,read,RootCodec.decode_encode valid⟩

theorem updateRow_iff {t u : Tree} {k : Key} {r : RootCodec.Row} :
    updateRow t k r = some u ↔ RootCodec.Valid r ∧
      Mutation.commit t [.update k (RootCodec.encode r)] = some u := by
  simp [updateRow,RootCodec.bounds_iff,update_eq]

theorem update_exists (t : Tree) (k : Key) (bs : Blob) :
    (∃ u, update t k bs = some u) ↔ ∃ prev, get t k = some prev := by
  simp only [get_eq,update_apply,Mutation.update_iff]

theorem update_effects {t u : Tree} {k : Key} {bs : Blob} (ok : Mutation.canonical t)
    (run : update t k bs = some u) :
    Mutation.canonical u ∧ get u k = some bs ∧
      ∀ q, q ≠ k → get u q = get t q := by
  have done := run
  rw [update_eq] at done
  rw [update_apply] at run
  obtain ⟨_,key,other⟩ := Mutation.edit_correct ok.1 run
  exact ⟨Mutation.commit_canonical ok done,(get_eq ..).trans key,
    fun q ne => by rw [get_eq,get_eq]; exact other q ne⟩

theorem updateRow_effects {t u : Tree} {k : Key} {r : RootCodec.Row}
    (ok : Mutation.canonical t) (run : updateRow t k r = some u) :
    Mutation.canonical u ∧ getRow u k = some r ∧
      ∀ q, q ≠ k → getRow u q = getRow t q := by
  obtain ⟨valid,done⟩ := updateRow_iff.mp run
  rw [← update_eq] at done
  obtain ⟨cu,key,other⟩ := update_effects ok done
  exact ⟨cu,getRow_iff.mpr ⟨valid,(get_eq ..).symm.trans key⟩,
    fun q ne => by rw [getRow,getRow,other q ne]⟩

theorem pair_rows {k l : Key} (ne : k ≠ l) {a b : RootCodec.Row}
    (ha : RootCodec.Valid a) (hb : RootCodec.Valid b) :
    let t := pair k (RootCodec.encode a) l (RootCodec.encode b)
    Mutation.canonical t ∧ getRow t k = some a ∧ getRow t l = some b := by
  obtain ⟨ok,left,right⟩ := pair_ok ne (RootCodec.encode a) (RootCodec.encode b)
  exact ⟨ok,getRow_iff.mpr ⟨ha,(get_eq ..).symm.trans left⟩,
    getRow_iff.mpr ⟨hb,(get_eq ..).symm.trans right⟩⟩

theorem updateTwo_rows {t u : Tree} {k l : Key} {a b : RootCodec.Row}
    (ok : Mutation.canonical t) (ne : k ≠ l)
    (ha : RootCodec.Valid a) (hb : RootCodec.Valid b)
    (done : updateTwo t k (RootCodec.encode a) l (RootCodec.encode b) = some u) :
    Mutation.canonical u ∧ getRow u k = some a ∧ getRow u l = some b ∧
      ∀ q, q ≠ k → q ≠ l → get u q = get t q := by
  obtain ⟨v,first,last⟩ := Option.bind_eq_some.mp done
  obtain ⟨cv,left,rest⟩ := update_effects ok first
  obtain ⟨cu,right,keep⟩ := update_effects cv last
  exact ⟨cu,getRow_iff.mpr ⟨ha,(get_eq ..).symm.trans ((keep k ne).trans left)⟩,
    getRow_iff.mpr ⟨hb,(get_eq ..).symm.trans right⟩,
    fun q nk nl => (keep q nl).trans (rest q nk)⟩

def transaction (h : Hash) (m : TxMap.Meta) (r : Settlement.Receipt) : Tree :=
  singleton (TxMap.txID h r) (TxMap.payload m r)

theorem transaction_eq (h : Hash) (m : TxMap.Meta) (r : Settlement.Receipt) :
    some (transaction h m r) = TxMap.build h m [r] :=
  singleton_eq _ _

theorem transaction_get (h : Hash) (m : TxMap.Meta) (r : Settlement.Receipt) :
    get (transaction h m r) (TxMap.txID h r) = some (TxMap.payload m r) := by
  simp [transaction,singleton_get,sameKey_iff]

#print axioms get_eq
#print axioms update_eq
#print axioms updateTwo_eq
#print axioms singleton_eq
#print axioms pair_eq
#print axioms pair_ok
#print axioms getRow_iff
#print axioms updateRow_iff
#print axioms updateTwo_rows
#print axioms transaction_eq
#print axioms transaction_get

end XRPL.TreeUpdate
