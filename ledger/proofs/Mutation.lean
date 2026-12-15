import SHAMap

/-! Immutable account-state SHAMap edits corresponding to XRPLF/rippled 3.5.0.
A zero-branch root is represented by Tree.empty. A populated root remains
an inner node. See Mutation.md for the abstraction boundary. -/
namespace XRPL.Mutation

open SHAMap
open scoped Classical
noncomputable section

abbrev Region := Key → Prop

def child (P : Region) (d : Nat) (i : Branch) : Region :=
  fun k => P k ∧ selectBranch k d = i

def shared (P : Region) (d : Nat) : Prop :=
  ∀ a b, P a → P b → ∀ i < d, selectBranch a i = selectBranch b i

def layout (P : Region) (d : Nat) : Tree → Prop
  | .empty => True
  | .leaf _ k => P k
  | .inner c => d < 64 ∧ ∀ i, layout (child P d i) (d+1) (c i)

theorem shared_child {P : Region} {d : Nat} (h : shared P d) (i : Branch) :
    shared (child P d i) (d+1) := by
  intro a b ha hb j hj
  by_cases e : j = d
  · subst j
    exact ha.2.trans hb.2.symm
  · exact h a b ha.1 hb.1 j (by omega)

def slots (i : Branch) (t : Tree) : Branch → Tree := fun j => if j = i then t else .empty

theorem single_branch {P : Region} {d : Nat} {i : Branch} {t : Tree}
    (hd : d < 64) (ht : layout (child P d i) (d+1) t) :
    layout P d (.inner (slots i t)) := by
  rw [layout]
  refine ⟨hd, fun j => ?_⟩
  by_cases he : j = i
  · subst j
    simpa [slots] using ht
  · simp [slots, he, layout]

/-- Split a leaf by descending until the first differing nibble. The
    fuel-zero case is proved unreachable for distinct keys in one region. -/
def fork (a : Key) (x : Blob) (b : Key) (y : Blob) (d : Nat) : Nat → Tree
  | 0 => .empty
  | fuel+1 =>
    let i := selectBranch a d
    let j := selectBranch b d
    if i = j then .inner (slots i (fork a x b y (d+1) fuel))
    else .inner (fun z => if z = i then .leaf x a else slots j (.leaf y b) z)

theorem fork_correct {a b : Key} (x y : Blob) (ne : a ≠ b)
    {P : Region} {d fuel : Nat} (width : d + fuel = 64)
    (h : shared P d) (ha : P a) (hb : P b) :
    layout P d (fork a x b y d fuel) ∧
    ∀ q, lookup q d (fork a x b y d fuel) =
      if a = q then some x else if b = q then some y else none := by
  induction fuel generalizing P d with
  | zero =>
    exact False.elim (ne (key_binding a b (fun i hi => h a b ha hb i (by omega))))
  | succ fuel ih =>
    have hd : d < 64 := by omega
    rw [fork]
    split
    · rename_i eq
      obtain ⟨shape, look⟩ := ih (P := child P d (selectBranch a d))
        (d := d+1) (by omega) (shared_child h _) ⟨ha,rfl⟩ ⟨hb,eq.symm⟩
      refine ⟨single_branch hd shape, fun q => ?_⟩
      rw [lookup, if_pos hd]
      by_cases e : selectBranch q d = selectBranch a d
      · simp only [slots, e, if_true, look]
      · have n₁ : a ≠ q := fun u => e (u ▸ rfl)
        have n₂ : b ≠ q := fun u => e (u ▸ eq.symm)
        simp [slots, e, lookup, n₁, n₂]
    · rename_i diff
      constructor
      · rw [layout]
        refine ⟨hd, fun i => ?_⟩
        unfold slots
        split
        · rename_i e
          exact (show layout _ _ (.leaf x a) from by rw [layout]; exact ⟨ha,e.symm⟩)
        · split
          · rename_i e
            rw [layout]
            exact ⟨hb,e.symm⟩
          · exact True.intro
      · intro q
        rw [lookup, if_pos hd]
        by_cases e : selectBranch q d = selectBranch a d
        · have n : b ≠ q := fun u => diff (e.symm.trans (congrArg (fun k => selectBranch k d) u.symm))
          simp [e, lookup, n]
        · have n : a ≠ q := fun u => e (u ▸ rfl)
          by_cases e' : selectBranch q d = selectBranch b d
          · simp only [slots, e, e', if_false, if_true, lookup, n, Ne.symm diff]
          · have n' : b ≠ q := fun u => e' (u ▸ rfl)
            simp [slots, e, e', lookup, n, n']


/-- Structural analogue of onlyBelow. Every inner node on the chain
    has exactly one nonempty branch and the chain terminates at this leaf. -/
inductive Only : Tree → Key → Blob → Prop where
  | here (k : Key) (v : Blob) : Only (.leaf v k) k v
  | via {c : Branch → Tree} {i : Branch} {k : Key} {v : Blob}
      (rest : Only (c i) k v) (empty : ∀ j, j ≠ i → c j = .empty) :
      Only (.inner c) k v

theorem only_lookup {k : Key} {v : Blob} {t : Tree} (one : Only t k v)
    {P : Region} {d : Nat} (ok : layout P d t) :
    P k ∧ ∀ q, lookup q d t = lookup q d (.leaf v k) := by
  induction one generalizing P d with
  | here => exact ⟨ok, fun _ => rfl⟩
  | @via c i k v rest empty ih =>
    rw [layout] at ok
    obtain ⟨mem, prev⟩ := ih (ok.2 i)
    refine ⟨mem.1, fun q => ?_⟩
    simp only [lookup, ok.1, if_true]
    by_cases h : selectBranch q d = i
    · rw [h, prev, lookup]
    · have ne : k ≠ q := fun eq => h (eq ▸ mem.2)
      rw [empty _ h]
      simp [lookup, ne]

theorem only_unique {k l : Key} {v w : Blob} {t : Tree} {P : Region} {d : Nat}
    (ok : layout P d t) (one : Only t k v) (two : Only t l w) : k = l ∧ v = w := by
  have h := ((only_lookup one ok).2 k).symm.trans ((only_lookup two ok).2 k)
  by_cases hk : l = k
  · subst l
    simp [lookup] at h
    exact ⟨rfl, h⟩
  · simp [lookup, hk] at h

def pack (d : Nat) (c : Branch → Tree) : Tree :=
  if ∀ i, c i = .empty then .empty
  else if d = 0 then .inner c
  else if one : ∃ p : Key × Blob, Only (.inner c) p.1 p.2 then
    .leaf one.choose.2 one.choose.1
  else .inner c

theorem pack_correct {P : Region} {d : Nat} {c : Branch → Tree}
    (ok : layout P d (.inner c)) :
    layout P d (pack d c) ∧ ∀ q, lookup q d (pack d c) = lookup q d (.inner c) := by
  unfold pack
  split
  · rename_i empty
    refine ⟨True.intro, fun q => ?_⟩
    rw [layout] at ok
    rw [lookup, lookup, if_pos ok.1, empty, lookup]
  · split
    · exact ⟨ok, fun _ => rfl⟩
    · split
      · rename_i one
        obtain ⟨mem, h⟩ := only_lookup one.choose_spec ok
        exact ⟨mem, fun q => (h q).symm⟩
      · exact ⟨ok, fun _ => rfl⟩

def fresh (d : Nat) (k : Key) (v : Blob) : Tree :=
  if d = 0 then .inner (slots (selectBranch k d) (.leaf v k)) else .leaf v k

theorem fresh_correct {P : Region} {k : Key} (mem : P k) (d : Nat) (v : Blob) :
    layout P d (fresh d k v) ∧ ∀ q, lookup q d (fresh d k v) = if k = q then some v else none := by
  unfold fresh
  split
  · rename_i hd
    refine ⟨single_branch (by omega) ?_, fun q => ?_⟩
    · rw [layout]
      exact ⟨mem, rfl⟩
    · rw [lookup, if_pos (by omega : d < 64)]
      by_cases h : selectBranch q d = selectBranch k d
      · simp [slots, h, lookup]
      · have n : k ≠ q := fun e => h (e ▸ rfl)
        simp [slots, h, n, lookup]
  · exact ⟨mem, fun q => by rw [lookup]⟩

def replace (c : Branch → Tree) (i : Branch) (t : Tree) : Branch → Tree :=
  fun j => if j = i then t else c j

/-- A common implementation after checking operation preconditions.
    Some writes a value, none removes it. Only the traversed branch changes. -/
def assign (k : Key) (value : Option Blob) (d : Nat) : Tree → Tree
  | .empty => match value with
    | none => .empty
    | some v => fresh d k v
  | .leaf w l => match value with
    | none => if k = l then .empty else .leaf w l
    | some v => if k = l then .leaf v k else fork k v l w d (64-d)
  | .inner c =>
    let i := selectBranch k d
    let next := replace c i (assign k value (d+1) (c i))
    if value.isNone then pack d next else .inner next


theorem assign_correct {P : Region} {k : Key} {d : Nat} {t : Tree}
    (value : Option Blob) (hd : d ≤ 64) (h : shared P d)
    (mem : P k) (ok : layout P d t) :
    layout P d (assign k value d t) ∧
    ∀ q, lookup q d (assign k value d t) = if k = q then value else lookup q d t := by
  induction t generalizing P d with
  | empty =>
    cases value with
    | none => simp [layout, assign, lookup]
    | some v => simpa [assign, lookup] using fresh_correct mem d v
  | leaf w l =>
    rw [layout] at ok
    cases value with
    | none =>
      by_cases same : k = l
      · subst l
        refine ⟨by simp [assign, layout], fun q => ?_⟩
        by_cases hq : k = q <;> simp [assign, lookup, hq]
      · refine ⟨by simp [assign, same, layout, ok], fun q => ?_⟩
        by_cases hq : k = q
        · subst q
          simp [assign, same, Ne.symm same, lookup]
        · simp [assign, same, hq]
    | some v =>
      by_cases same : k = l
      · subst l
        refine ⟨by simp [assign, layout, mem], fun q => ?_⟩
        by_cases hq : k = q <;> simp [assign, lookup, hq]
      · simpa only [assign, same, if_false, lookup] using
          fork_correct v w same (fuel := 64-d) (by omega) h mem ok
  | inner c ih =>
    rw [layout] at ok
    let i := selectBranch k d
    let next := replace c i (assign k value (d+1) (c i))
    obtain ⟨shape, look⟩ := ih i (by omega : d + 1 ≤ 64) (shared_child h i)
      ⟨mem, rfl⟩ (ok.2 i)
    have normal : layout P d (.inner next) := by
      rw [layout]
      refine ⟨ok.1, fun j => ?_⟩
      by_cases eq : j = i
      · subst j
        simpa [next, replace] using shape
      · simpa [next, replace, eq] using ok.2 j
    have law (q : Key) : lookup q d (.inner next) =
        if k = q then value else lookup q d (.inner c) := by
      simp only [lookup, ok.1, if_true]
      by_cases eq : selectBranch q d = i
      · simp only [next, replace, eq, if_true, look]
      · have ne : k ≠ q := fun e => eq (e ▸ rfl)
        simp only [next, replace, eq, ne, if_false]
    rw [assign]
    split
    · obtain ⟨good, preserve⟩ := pack_correct normal
      exact ⟨good, fun q => (preserve q).trans (law q)⟩
    · exact ⟨normal, law⟩

def top : Region := fun _ => True

def rootForm : Tree → Prop
  | .leaf _ _ => False
  | _ => True

def well (t : Tree) := layout top 0 t ∧ rootForm t

theorem assign_root {t : Tree} (h : rootForm t) (k : Key) (v : Option Blob) :
    rootForm (assign k v 0 t) := by
  cases t with
  | empty => cases v <;> simp [assign, fresh, rootForm]
  | leaf => exact False.elim h
  | inner c =>
    rw [assign]
    split
    · unfold pack
      split <;> simp [rootForm]
    · exact True.intro

theorem write {t : Tree} (ok : well t) (k : Key) (v : Option Blob) :
    well (assign k v 0 t) ∧
    ∀ q, lookup q 0 (assign k v 0 t) = if k = q then v else lookup q 0 t := by
  obtain ⟨shape, law⟩ := assign_correct (k := k) v (by decide : 0 ≤ 64)
    (by intro a b ha hb i hi; omega) True.intro ok.1
  exact ⟨⟨shape, assign_root ok.2 k v⟩, law⟩


/-- The three state-map operations. Values are serialized account-state
    payloads. The result none at the operation level denotes a failed check. -/
inductive Edit where
  | insert (k : Key) (data : Blob)
  | update (k : Key) (data : Blob)
  | erase (k : Key)

def Edit.key : Edit → Key
  | .insert k _ | .update k _ | .erase k => k

def Edit.value : Edit → Option Blob
  | .insert _ v | .update _ v => some v
  | .erase _ => none

def Edit.enabled (op : Edit) (old : Option Blob) : Bool :=
  match op with
  | .insert _ _ => old.isNone
  | .update _ _ | .erase _ => old.isSome

def applyEdit (t : Tree) (e : Edit) : Option Tree :=
  if e.enabled (lookup e.key 0 t) then some (assign e.key e.value 0 t) else none

theorem apply_iff {t u : Tree} {e : Edit} :
    applyEdit t e = some u ↔
    e.enabled (lookup e.key 0 t) = true ∧ u = assign e.key e.value 0 t := by
  unfold applyEdit
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨h, eq.symm⟩, fun p => p.2.symm⟩
  · rename_i h
    exact ⟨fun eq => by contradiction, fun p => False.elim (h p.1)⟩

theorem edit_correct {s t : Tree} {e : Edit} (ok : well s) (step : applyEdit s e = some t) :
    well t ∧ lookup e.key 0 t = e.value ∧
    ∀ q, q ≠ e.key → lookup q 0 t = lookup q 0 s := by
  rw [(apply_iff.mp step).2]
  obtain ⟨shape, law⟩ := write ok e.key e.value
  exact ⟨shape, by rw [law, if_pos rfl], fun q ne => by rw [law, if_neg (Ne.symm ne)]⟩

theorem insert_iff (s : Tree) (k : Key) (x : Blob) :
    (∃ u, applyEdit s (.insert k x) = some u) ↔ lookup k 0 s = none := by
  cases h : lookup k 0 s <;> simp [applyEdit, Edit.key, Edit.enabled, h]

theorem update_iff (s : Tree) (k : Key) (x : Blob) :
    (∃ u, applyEdit s (.update k x) = some u) ↔ ∃ y, lookup k 0 s = some y := by
  cases h : lookup k 0 s <;> simp [applyEdit, Edit.key, Edit.enabled, h]

theorem erase_iff (s : Tree) (k : Key) :
    (∃ u, applyEdit s (.erase k) = some u) ↔ ∃ y, lookup k 0 s = some y := by
  cases h : lookup k 0 s <;> simp [applyEdit, Edit.key, Edit.enabled, h]

def commit (s : Tree) : List Edit → Option Tree
  | [] => some s
  | e :: es => (applyEdit s e).bind (fun t => commit t es)

/-- A reference model that sees only keys and their optional values. -/
def replay (q : Key) (initial : Option Blob) : List Edit → Option Blob
  | [] => initial
  | e :: es => replay q (if e.key = q then e.value else initial) es

theorem commit_correct {s t : Tree} {es : List Edit}
    (ok : well s) (done : commit s es = some t) :
    well t ∧ ∀ q, lookup q 0 t = replay q (lookup q 0 s) es := by
  induction es generalizing s with
  | nil =>
    simp [commit] at done
    subst t
    exact ⟨ok, fun _ => rfl⟩
  | cons e es ih =>
    cases he : applyEdit s e with
    | none => simp [commit, he] at done
    | some u =>
      simp [commit, he] at done
      have hu := (apply_iff.mp he).2
      subst u
      obtain ⟨good, law⟩ := write ok e.key e.value
      obtain ⟨good', law'⟩ := ih good done
      exact ⟨good', fun q => by rw [law', law, replay]⟩

theorem untouched {s t : Tree} {es : List Edit} {q : Key}
    (ok : well s) (done : commit s es = some t) (untouchedKey : ∀ e ∈ es, e.key ≠ q) :
    lookup q 0 t = lookup q 0 s := by
  rw [(commit_correct ok done).2]
  clear done
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [replay, if_neg (untouchedKey e (.head _))]
    exact ih (fun op ho => untouchedKey op (.tail _ ho))

theorem committed_proof {s t : Tree} {es : List Edit}
    (ok : well s) (done : commit s es = some t) (h : Hash) (q : Key) :
    verifyProofPath h q (root h t) (walk h q 0 t).reverse =
    replay q (lookup q 0 s) es := by
  rw [complete, (commit_correct ok done).2]

theorem changed_root {s t : Tree} {es : List Edit} {h : Hash} {q : Key}
    (ok : well s) (done : commit s es = some t)
    (changed : lookup q 0 s ≠ replay q (lookup q 0 s) es)
    (same : root h s = root h t) :
    ∃ x ∈ walk h q 0 s, ∃ y ∈ walk h q 0 t, HashException h x y := by
  apply binding_reduction same
  rw [(commit_correct ok done).2]
  exact changed


/-! Normal form. Nonempty inner nodes have a reachable leaf. Beneath
    the root, an inner node always contains at least two distinct keys. -/

def occupied (d : Nat) (t : Tree) := ∃ k v, lookup k d t = some v

def many (d : Nat) (t : Tree) := ∀ a, ∃ k v, k ≠ a ∧ lookup k d t = some v

def normal (d : Nat) : Tree → Prop
  | .empty | .leaf _ _ => True
  | .inner c => (∀ i, normal (d+1) (c i)) ∧ occupied d (.inner c) ∧
      (d ≠ 0 → many d (.inner c))

theorem lookup_region {P : Region} {d : Nat} {t : Tree} {k : Key} {v : Blob}
    (ok : layout P d t) (found : lookup k d t = some v) : P k := by
  induction t generalizing P d with
  | empty => contradiction
  | leaf w l =>
    rw [lookup] at found
    split at found
    · rename_i h
      subst l
      exact ok
    · contradiction
  | inner c ih =>
    rw [layout] at ok
    rw [lookup, if_pos ok.1] at found
    exact (ih (selectBranch k d) (ok.2 _) found).1

theorem lift_child {P : Region} {d : Nat} {c : Branch → Tree} {k : Key} {v : Blob}
    (ok : layout P d (.inner c)) {i : Branch}
    (found : lookup k (d+1) (c i) = some v) : lookup k d (.inner c) = some v := by
  rw [layout] at ok
  have eq := (lookup_region (ok.2 i) found).2
  rw [lookup, if_pos ok.1, eq, found]

theorem nonempty_occupied {d : Nat} {t : Tree} (hn : normal d t) (ne : t ≠ .empty) :
    occupied d t := by
  cases t with
  | empty => contradiction
  | leaf v k => exact ⟨k, v, by simp [lookup]⟩
  | inner c =>
    rw [normal] at hn
    exact hn.2.1

theorem many_occupied {d : Nat} {t : Tree} (h : many d t) : occupied d t := by
  obtain ⟨k,v,_,e⟩ := h (fun _ => 0)
  exact ⟨k,v,e⟩

theorem many_or_only {P : Region} {d : Nat} {c : Branch → Tree}
    (ok : layout P d (.inner c)) (children : ∀ i, normal (d+1) (c i))
    (nonempty : ¬∀ i, c i = .empty) :
    many d (.inner c) ∨ ∃ p : Key × Blob, Only (.inner c) p.1 p.2 := by
  apply Classical.byContradiction
  intro failed
  have notMany : ¬ many d (.inner c) := fun m => failed (.inl m)
  unfold many at notMany
  obtain ⟨a,ha⟩ := Classical.not_forall.mp notMany
  have allSame (i : Branch) (k : Key) (v : Blob)
      (h : lookup k (d+1) (c i) = some v) : k = a := by
    apply Classical.byContradiction
    intro hne
    exact ha ⟨k, v, hne, lift_child ok h⟩
  have oneIndex (i : Branch) (h : c i ≠ .empty) : selectBranch a d = i := by
    obtain ⟨k,v,hit⟩ := nonempty_occupied (children i) h
    have eq := allSame i k v hit
    subst k
    rw [layout] at ok
    exact (lookup_region (ok.2 i) hit).2
  obtain ⟨i,hi⟩ := Classical.not_forall.mp nonempty
  have others (j : Branch) (ne : j ≠ i) : c j = .empty := by
    apply Classical.byContradiction
    intro h
    exact ne ((oneIndex _ h).symm.trans (oneIndex _ hi))
  have hn := children i
  cases e : c i with
  | empty => contradiction
  | leaf v k =>
    exact failed (.inr ⟨(k,v), .via (i := i) (by rw [e]; exact .here _ _) others⟩)
  | inner f =>
    rw [e, normal] at hn
    obtain ⟨k,v,ne,hit⟩ := hn.2.2 (by omega) a
    rw [← e] at hit
    exact ne (allSame i k v hit)

theorem pack_normal {P : Region} {d : Nat} {c : Branch → Tree}
    (ok : layout P d (.inner c)) (children : ∀ i, normal (d+1) (c i)) :
    normal d (pack d c) := by
  unfold pack
  split
  · exact True.intro
  · rename_i ne
    split
    · rename_i hd
      rw [normal]
      obtain ⟨i,hi⟩ := Classical.not_forall.mp ne
      obtain ⟨k,v,hit⟩ := nonempty_occupied (children i) hi
      exact ⟨children, ⟨k,v,lift_child ok hit⟩, fun h => False.elim (h hd)⟩
    · split
      · exact True.intro
      · rename_i no
        have m := (many_or_only ok children ne).resolve_right no
        rw [normal]
        exact ⟨children,many_occupied m,fun _ => m⟩


theorem normal_of_many {d : Nat} {c : Branch → Tree}
    (kids : ∀ i, normal (d+1) (c i)) (m : many d (.inner c)) : normal d (.inner c) := by
  rw [normal]
  exact ⟨kids, many_occupied m, fun _ => m⟩

theorem fork_normal {a b : Key} (x y : Blob) (ne : a ≠ b)
    {P : Region} {d fuel : Nat} (width : d + fuel = 64)
    (h : shared P d) (ha : P a) (hb : P b) :
    normal d (fork a x b y d fuel) := by
  induction fuel generalizing P d with
  | zero =>
    exact False.elim (ne (key_binding a b (fun i hi => h a b ha hb i (by omega))))
  | succ fuel ih =>
    have m : many d (fork a x b y d (fuel+1)) := by
      have law := (fork_correct x y ne width h ha hb).2
      intro q
      by_cases eq : a = q
      · subst q
        exact ⟨b,y,Ne.symm ne, by rw [law, if_neg ne, if_pos rfl]⟩
      · exact ⟨a,x,eq, by rw [law, if_pos rfl]⟩
    rw [fork] at m ⊢
    by_cases e : selectBranch a d = selectBranch b d
    · rw [if_pos e] at m ⊢
      apply normal_of_many _ m
      intro i
      unfold slots
      split
      · exact ih (d := d+1) (by omega) (shared_child h (selectBranch a d))
          ⟨ha,rfl⟩ ⟨hb,e.symm⟩
      · exact True.intro
    · rw [if_neg e] at m ⊢
      apply normal_of_many _ m
      intro i
      unfold slots
      (repeat' split) <;> exact True.intro

theorem fresh_normal (d : Nat) (k : Key) (v : Blob) : normal d (fresh d k v) := by
  unfold fresh
  split
  · rename_i h
    rw [normal]
    refine ⟨fun i => ?_, ⟨k,v,?_⟩, fun hd => False.elim (hd h)⟩
    · unfold slots
      split <;> exact True.intro
    · simp [h, slots, lookup]
  · exact True.intro

theorem assign_normal {P : Region} {k : Key} {d : Nat} {t : Tree}
    (value : Option Blob) (hd : d ≤ 64) (h : shared P d)
    (mem : P k) (ok : layout P d t) (hn : normal d t) :
    normal d (assign k value d t) := by
  induction t generalizing P d with
  | empty =>
    cases value with
    | none => exact True.intro
    | some v => exact fresh_normal d k v
  | leaf w l =>
    cases value with
    | none =>
      simp only [assign]
      split <;> exact True.intro
    | some v =>
      simp only [assign]
      split
      · exact True.intro
      · rename_i ne
        exact fork_normal v w ne (by omega) h mem ok
  | inner c ih =>
    have law := (assign_correct value hd h mem ok).2
    rw [layout] at ok
    rw [normal] at hn
    let i := selectBranch k d
    let next := replace c i (assign k value (d+1) (c i))
    have good : layout P d (.inner next) := by
      rw [layout]
      refine ⟨ok.1, fun j => ?_⟩
      by_cases e : j = i
      · subst j
        have hp := (assign_correct (k := k) value (by omega : d+1 ≤ 64)
          (shared_child h i) ⟨mem,rfl⟩ (ok.2 i)).1
        simpa [next,replace] using hp
      · simpa [next,replace,e] using ok.2 j
    have children (j : Branch) : normal (d+1) (next j) := by
      by_cases e : j = i
      · subst j
        have hp := ih i (by omega) (shared_child h i) ⟨mem,rfl⟩ (ok.2 i) (hn.1 i)
        simpa [next,replace] using hp
      · simpa [next,replace,e] using hn.1 j
    cases value with
    | none =>
      simp only [assign, Option.isNone_none, if_true]
      exact pack_normal good children
    | some v =>
      simp only [assign, Option.isNone_some, Bool.false_eq_true, if_false] at law ⊢
      rw [normal]
      refine ⟨children, ⟨k,v,by rw [law, if_pos rfl]⟩, fun nz q => ?_⟩
      obtain ⟨a,x,ne,hit⟩ := hn.2.2 nz q
      by_cases e : k = a
      · exact ⟨a,v,ne,by rw [law, if_pos e]⟩
      · exact ⟨a,x,ne,by rw [law, if_neg e,hit]⟩

def canonical (t : Tree) := well t ∧ normal 0 t

theorem empty_canonical : canonical .empty := ⟨⟨True.intro,True.intro⟩,True.intro⟩

theorem write_canonical {s : Tree} (h : canonical s) (k : Key) (v : Option Blob) :
    canonical (assign k v 0 s) :=
  ⟨(write h.1 k v).1, assign_normal v (by decide : 0 ≤ 64)
    (by intro a b ha hb i hi; omega) True.intro h.1.1 h.2⟩

theorem commit_canonical {s t : Tree} {es : List Edit}
    (ok : canonical s) (done : commit s es = some t) : canonical t := by
  induction es generalizing s with
  | nil =>
    simp [commit] at done
    exact done ▸ ok
  | cons e es ih =>
    cases he : applyEdit s e with
    | none => simp [commit, he] at done
    | some u =>
      simp [commit, he] at done
      apply ih _ done
      rw [(apply_iff.mp he).2]
      exact write_canonical ok _ _


theorem no_leaf_many {v : Blob} {k : Key} {t : Tree} {d : Nat}
    (multi : many d t) (same : ∀ q, lookup q d t = lookup q d (.leaf v k)) : False := by
  obtain ⟨j,w,ne,hit⟩ := multi k
  rw [same,lookup,if_neg (Ne.symm ne)] at hit
  contradiction

theorem lookup_ext {s t : Tree} {P : Region} {d : Nat}
    (ls : layout P d s) (lt : layout P d t) (ns : normal d s) (nt : normal d t)
    (rs : d = 0 → rootForm s) (rt : d = 0 → rootForm t)
    (same : ∀ q, lookup q d s = lookup q d t) : s = t := by
  induction s generalizing P d t with
  | empty =>
    by_cases e : t = .empty
    · exact e.symm
    obtain ⟨k,v,hit⟩ := nonempty_occupied nt e
    rw [← same, lookup] at hit
    contradiction
  | leaf v k =>
    cases t with
    | empty =>
      have h := same k
      simp [lookup] at h
    | leaf w l =>
      have h := same k
      by_cases e : l = k
      · subst l
        simp [lookup] at h
        rw [h]
      · simp [lookup,e] at h
    | inner c =>
      have nz : d ≠ 0 := fun e => rs e
      rw [normal] at nt
      exact False.elim (no_leaf_many (nt.2.2 nz) (fun q => (same q).symm))
  | inner c ih =>
    rw [normal] at ns
    cases t with
    | empty =>
      obtain ⟨k,v,hit⟩ := ns.2.1
      rw [same, lookup] at hit
      contradiction
    | leaf w l =>
      have nz : d ≠ 0 := fun e => rt e
      exact False.elim (no_leaf_many (ns.2.2 nz) same)
    | inner f =>
      rw [layout] at ls lt
      rw [normal] at nt
      apply congrArg Tree.inner
      funext i
      apply ih i (ls.2 i) (lt.2 i) (ns.1 i) (nt.1 i)
        (fun h => by omega) (fun h => by omega)
      intro q
      by_cases e : selectBranch q d = i
      · simpa only [lookup, ls.1, if_true, e] using same q
      · cases left : lookup q (d+1) (c i) with
        | some v => exact False.elim (e (lookup_region (ls.2 i) left).2)
        | none =>
          cases right : lookup q (d+1) (f i) with
          | some v => exact False.elim (e (lookup_region (lt.2 i) right).2)
          | none => rfl

theorem canonical_unique {s t : Tree} (hs : canonical s) (ht : canonical t)
    (same : ∀ q, lookup q 0 s = lookup q 0 t) : s = t :=
  lookup_ext hs.1.1 ht.1.1 hs.2 ht.2 (fun _ => hs.1.2) (fun _ => ht.1.2) same

theorem writes_commute {s : Tree} (ok : canonical s) {k l : Key}
    (diff : k ≠ l) (x y : Option Blob) :
    assign l y 0 (assign k x 0 s) = assign k x 0 (assign l y 0 s) := by
  have a := write_canonical ok k x
  have b := write_canonical ok l y
  apply canonical_unique (write_canonical a _ _) (write_canonical b _ _)
  intro q
  rw [(write a.1 ..).2, (write b.1 ..).2, (write ok.1 ..).2, (write ok.1 ..).2]
  by_cases h : k = q
  · subst q
    simp [Ne.symm diff]
  · simp [h]

theorem write_reversal {s : Tree} (ok : canonical s) (k : Key) (v : Option Blob) :
    assign k (lookup k 0 s) 0 (assign k v 0 s) = s := by
  have a := write_canonical ok k v
  apply canonical_unique (write_canonical a _ _) ok
  intro q
  rw [(write a.1 ..).2, (write ok.1 ..).2]
  by_cases h : k = q
  · subst q
    simp
  · simp [h]


/-- A raw state table has one final action per key. The edit's presence
    precondition is tested against the original state. -/
def ready (s : Tree) (es : List Edit) : Prop :=
  (es.map Edit.key).Nodup ∧ ∀ e ∈ es, e.enabled (lookup e.key 0 s) = true

theorem ready_iff {s : Tree} {es : List Edit} (ok : well s) (nd : (es.map Edit.key).Nodup) :
    ready s es ↔ ∃ t, commit s es = some t := by
  induction es generalizing s with
  | nil => simp [ready, commit]
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have apart (f : Edit) (hf : f ∈ es) : f.key ≠ e.key :=
      fun eq => nd.1 (List.mem_map.mpr ⟨f,hf,eq⟩)
    have pass (u : Tree) (he : applyEdit s e = some u) :
        ready s (e :: es) ↔ ready u es := by
      have law := (edit_correct ok he).2.2
      constructor
      · intro hr
        refine ⟨nd.2, fun f hf => ?_⟩
        rw [law _ (apart f hf)]
        exact hr.2 f (.tail _ hf)
      · intro hr
        refine ⟨by rw [List.map_cons, List.nodup_cons]; exact nd, ?_⟩
        intro f hf
        rcases List.mem_cons.mp hf with eq | inTail
        · subst f
          exact (apply_iff.mp he).1
        · rw [← law _ (apart f inTail)]
          exact hr.2 _ inTail
    cases he : applyEdit s e with
    | none =>
      have notReady : ¬ ready s (e :: es) := by
        intro hr
        have h := hr.2 e (.head _)
        simp [applyEdit,h] at he
      simp [notReady, commit, he]
    | some u =>
      rw [pass u he, ih (edit_correct ok he).1 nd.2]
      simp [commit, he]

theorem committed_value {s t : Tree} {es : List Edit} {e : Edit} (ok : well s)
    (nd : (es.map Edit.key).Nodup) (done : commit s es = some t) (inside : e ∈ es) :
    lookup e.key 0 t = e.value := by
  induction es generalizing s with
  | nil => contradiction
  | cons f fs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    cases he : applyEdit s f with
    | none => simp [commit, he] at done
    | some u =>
      simp [commit, he] at done
      obtain ⟨good, law, _⟩ := edit_correct ok he
      rcases List.mem_cons.mp inside with eq | tail
      · subst f
        rw [untouched good done, law]
        exact fun op hop same => nd.1 (List.mem_map.mpr ⟨op,hop,same⟩)
      · exact ih good nd.2 done tail

/-- For a ready journal, *all* permutations succeed with exactly the same
    final tree. This concerns disjoint entry actions, not transaction order. -/
theorem journal_order {s : Tree} {es : List Edit} (ok : canonical s) (hr : ready s es) :
    ∃ t, canonical t ∧ ∀ fs, es.Perm fs → commit s fs = some t := by
  obtain ⟨t,done⟩ := (ready_iff ok.1 hr.1).mp hr
  have ct := commit_canonical ok done
  refine ⟨t,ct,fun fs perm => ?_⟩
  have other : ready s fs :=
    ⟨(perm.map Edit.key).nodup hr.1, fun e he => hr.2 e (perm.mem_iff.mpr he)⟩
  obtain ⟨u,done'⟩ := (ready_iff ok.1 other.1).mp other
  have eq : t = u := by
    apply canonical_unique ct (commit_canonical ok done')
    intro q
    by_cases hit : q ∈ es.map Edit.key
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
      subst q
      exact (committed_value ok.1 hr.1 done he).trans
        (committed_value ok.1 other.1 done' (perm.mem_iff.mp he)).symm
    · have absent : ∀ e ∈ es, e.key ≠ q := fun e he eq =>
        hit (List.mem_map.mpr ⟨e,he,eq⟩)
      have absent' : ∀ e ∈ fs, e.key ≠ q :=
        fun e he => absent e (perm.mem_iff.mpr he)
      exact (untouched ok.1 done absent).trans (untouched ok.1 done' absent').symm
  rw [eq, done']

theorem journal_root {s t u : Tree} {es fs : List Edit} (h : Hash)
    (ok : canonical s) (nd : (es.map Edit.key).Nodup) (perm : es.Perm fs)
    (first : commit s es = some t) (second : commit s fs = some u) :
    root h t = root h u := by
  have hr := (ready_iff ok.1 nd).mpr ⟨t,first⟩
  obtain ⟨v,_,same⟩ := journal_order ok hr
  have et := Option.some.inj (first.symm.trans (same es (.refl _)))
  have eu := Option.some.inj (second.symm.trans (same fs perm))
  rw [et,eu]


/-- An insert into a fresh key followed by its erasure restores the original
    compacted tree, including all levels that had been split for insertion. -/
theorem insert_erase {s : Tree} {k : Key} (ok : canonical s)
    (freshKey : lookup k 0 s = none) (x : Blob) :
    commit s [.insert k x, .erase k] = some s := by
  have step : applyEdit s (.insert k x) = some (assign k (some x) 0 s) :=
    apply_iff.mpr ⟨by simp [Edit.enabled, Edit.key, freshKey], rfl⟩
  have found : lookup k 0 (assign k (some x) 0 s) = some x :=
    (edit_correct ok.1 step).2.1
  have undo := write_reversal ok k (some x)
  rw [freshKey] at undo
  have back : applyEdit (assign k (some x) 0 s) (.erase k) = some s :=
    apply_iff.mpr ⟨by simp [Edit.enabled, Edit.key, found], undo.symm⟩
  simp [commit, step, back]

/-- An arbitrary pair of distinct keys can actually be inserted into a
    fresh map. They may have a common prefix of up to 63 nibbles. -/
theorem two_keys {a b : Key} (ne : a ≠ b) (x y : Blob) :
    ∃ t, canonical t ∧ commit .empty [.insert a x, .insert b y] = some t ∧
      commit .empty [.insert b y, .insert a x] = some t ∧
      lookup a 0 t = some x ∧ lookup b 0 t = some y := by
  let es : List Edit := [.insert a x, .insert b y]
  have hr : ready .empty es := by
    constructor
    · simp [es, Edit.key, ne]
    · intro e he
      simp [es] at he
      rcases he with rfl | rfl <;> rfl
  obtain ⟨t,ct,law⟩ := journal_order empty_canonical hr
  have done := law es (.refl _)
  refine ⟨t,ct,done,law _ (.swap ..),?_,?_⟩
  · exact committed_value (e := .insert a x) empty_canonical.1 hr.1 done (.head _)
  · exact committed_value (e := .insert b y) empty_canonical.1 hr.1 done (.tail _ (.head _))

/-- Any two distinct normalized states with equal roots witness a concrete
    hash exception along a distinguishing key, for an arbitrary hash. -/
theorem distinct_states {s t : Tree} {h : Hash} (hs : canonical s) (ht : canonical t)
    (diff : s ≠ t) (same : root h s = root h t) :
    ∃ k, ∃ x ∈ walk h k 0 s, ∃ y ∈ walk h k 0 t, HashException h x y := by
  have d : ¬∀ q, lookup q 0 s = lookup q 0 t :=
    fun he => diff (canonical_unique hs ht he)
  obtain ⟨q,ne⟩ := Classical.not_forall.mp d
  exact ⟨q, binding_reduction same ne⟩

end

#print axioms fork_correct
#print axioms only_unique
#print axioms pack_correct
#print axioms assign_correct
#print axioms edit_correct
#print axioms insert_iff
#print axioms update_iff
#print axioms erase_iff
#print axioms commit_correct
#print axioms committed_proof
#print axioms changed_root
#print axioms commit_canonical
#print axioms canonical_unique
#print axioms writes_commute
#print axioms write_reversal
#print axioms ready_iff
#print axioms journal_order
#print axioms journal_root
#print axioms insert_erase
#print axioms two_keys
#print axioms distinct_states

end XRPL.Mutation
