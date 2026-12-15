import Std

/-!
Account-state SHAMap model for rippled 3.5.0. Hash inputs model serialized
preimages. The verifier consumes decoded nodes, ordered from root to leaf.
See SHAMap.md for the limits of this abstraction.
-/
namespace XRPL.SHAMap

abbrev Key := Fin 32 → Fin 256
abbrev Branch := Fin 16
abbrev Blob := List (Fin 256)
abbrev Digest := Fin 32 → Fin 256

def byteIndex (d : Nat) : Fin 32 := ⟨min d 63 / 2, by omega⟩

def selectBranch (key : Key) (depth : Nat) : Branch :=
  let byte := (key (byteIndex depth)).val
  if min depth 63 % 2 = 1 then ⟨byte % 16, by omega⟩ else ⟨byte / 16, by omega⟩

theorem select_bounds (key : Key) (depth : Nat) :
    (byteIndex depth).val < 32 ∧ (selectBranch key depth).val < 16 :=
  ⟨(byteIndex depth).isLt, (selectBranch key depth).isLt⟩

theorem byte_reconstruction (key : Key) (i : Fin 32) :
    16 * (selectBranch key (2*i.val)).val + (selectBranch key (2*i.val+1)).val =
      (key i).val := by
  have h : byteIndex (2*i.val) = i := by apply Fin.ext; simp [byteIndex]; omega
  have h' : byteIndex (2*i.val+1) = i := by apply Fin.ext; simp [byteIndex]; omega
  have even : ¬min (2*i.val) 63 % 2 = 1 := by omega
  have odd : min (2*i.val+1) 63 % 2 = 1 := by omega
  simp only [selectBranch, h, h', even, odd, if_true, if_false]
  omega

/-- All 64 branch decisions uniquely determine a 256-bit key. -/
theorem key_binding (a b : Key)
    (same : ∀ d < 64, selectBranch a d = selectBranch b d) : a = b := by
  funext i
  apply Fin.ext
  rw [← byte_reconstruction a i, ← byte_reconstruction b i,
    same (2*i.val) (by omega), same (2*i.val+1) (by omega)]

inductive Node where
  | empty
  | leaf (payload : Blob) (key : Key)
  | inner (hashes : Branch → Digest)

abbrev Hash := Blob → Digest

def zeroDigest : Digest := fun _ => 0

/-- Account-state leaf (MLN) and inner (MIN) preimages. The empty
marker has a distinguished digest. Its encoding is never hashed. -/
def encode : Node → Blob
  | .empty => []
  | .leaf data key => 77 :: 76 :: 78 :: 0 :: (data ++ List.ofFn key)
  | .inner hashes => 77 :: 73 :: 78 :: 0 ::
      (List.ofFn (fun i => List.ofFn (hashes i))).flatten

def digest (h : Hash) : Node → Digest
  | .empty => zeroDigest
  | n => h (encode n)

theorem ofFn_unique {α : Type} {n : Nat} {x y : Fin n → α}
    (eq : List.ofFn x = List.ofFn y) : x = y := by
  funext i
  have e := congrArg (fun l => l[i.val]?) eq
  simpa [List.getElem?_ofFn, i.isLt] using e

theorem chunks_unique {xs ys : List Blob}
    (hx : ∀ x ∈ xs, x.length = 32) (hy : ∀ y ∈ ys, y.length = 32)
    (eq : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have len := hy y (by simp)
      have h := congrArg List.length eq
      simp [len] at h
      omega
  | cons x xs ih =>
    have len := hx x (by simp)
    cases ys with
    | nil =>
      have h := congrArg List.length eq
      simp [len] at h
    | cons y ys =>
      have len' := hy y (by simp)
      rw [List.flatten_cons, List.flatten_cons] at eq
      obtain ⟨rfl, tail⟩ := List.append_inj eq (len.trans len'.symm)
      rw [ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) tail]

theorem child_width (hs : Branch → Digest) :
    ∀ x ∈ List.ofFn (fun i => List.ofFn (hs i)), x.length = 32 := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  simp

/-- Data length is variable but the key suffix is fixed at 32 bytes.
Each inner node commits to sixteen fixed-width child hashes. -/
theorem encode_injective {x y : Node} (eq : encode x = encode y) : x = y := by
  cases x <;> cases y <;>
    simp only [encode, List.cons.injEq, List.cons_ne_nil, true_and,
      Node.inner.injEq, Node.leaf.injEq] at eq ⊢ <;> try contradiction
  all_goals try (have := (by decide : (76 : Fin 256) ≠ 73); exact False.elim (this eq.1))
  all_goals try (have := (by decide : (73 : Fin 256) ≠ 76); exact False.elim (this eq.1))
  · have len := congrArg List.length eq
    simp only [List.length_append, List.length_ofFn] at len
    obtain ⟨e, keys⟩ := List.append_inj eq (by omega)
    exact ⟨e, ofFn_unique keys⟩
  · have parts := chunks_unique (child_width _) (child_width _) eq
    have hashes := ofFn_unique parts
    funext i
    exact ofFn_unique (congrFun hashes i)

inductive Tree where
  | empty
  | leaf (payload : Blob) (key : Key)
  | inner (children : Branch → Tree)

def image (h : Hash) : Tree → Node
  | .empty => .empty
  | .leaf payload key => .leaf payload key
  | .inner c => .inner (fun i => digest h (image h (c i)))

def root (h : Hash) (t : Tree) : Digest := digest h (image h t)

open scoped Classical
noncomputable section

def lookup (k : Key) (d : Nat) : Tree → Option Blob
  | .empty => none
  | .leaf blob key => if key = k then some blob else none
  | .inner c => if d < 64 then lookup k (d+1) (c (selectBranch k d)) else none

/-- Includes an empty terminal for an absent branch. A successful
membership path always ends with a leaf. -/
def walk (h : Hash) (k : Key) (d : Nat) : Tree → List Node
  | .empty => [.empty]
  | .leaf blob key => [.leaf blob key]
  | .inner c => image h (.inner c) ::
      (if d < 64 then walk h k (d+1) (c (selectBranch k d)) else [])

def verify (h : Hash) (k : Key) (d : Nat) (expected : Digest) : List Node → Option Blob
  | [] => none
  | n :: rest =>
    if digest h n ≠ expected then none
    else match n with
      | .empty => none
      | .inner hashes =>
        if d < 64 then verify h k (d+1) (hashes (selectBranch k d)) rest else none
      | .leaf payload key =>
        if key = k ∧ rest = [] then some payload else none

/-- The C++ wire path is leaf first. Parsing is outside the model. -/
def verifyProofPath (h : Hash) (k : Key) (expected : Digest) (wire : List Node) :
    Option Blob :=
  if wire.length = 0 ∨ wire.length > 65 then none
  else verify h k 0 expected wire.reverse

def NoCollision (h : Hash) (xs ys : List Node) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, digest h x = digest h y → x = y

theorem walk_length (h : Hash) (k : Key) (d : Nat) (t : Tree) :
    0 < (walk h k d t).length ∧ (walk h k d t).length ≤ (64-d)+1 := by
  induction t generalizing d with
  | empty | leaf => simp [walk]
  | inner c ih =>
    rw [walk]
    by_cases hd : d < 64
    · have := ih (selectBranch k d) (d+1)
      simp only [hd, if_true, List.length_cons]
      omega
    · simp [hd]

/-- Verification of a tree's own decoded walk is complete. The result
also matches lookup when a branch is absent or the leaf key differs. -/
theorem own_walk (h : Hash) (k : Key) (d : Nat) (t : Tree) :
    verify h k d (root h t) (walk h k d t) = lookup k d t := by
  induction t generalizing d with
  | empty => simp [verify, walk, root, image, lookup]
  | leaf p key => simp [verify, walk, root, image, lookup]
  | inner c ih =>
    by_cases hd : d < 64
    · simpa [verify, walk, root, image, lookup, hd] using ih (selectBranch k d) (d+1)
    · simp [verify, walk, root, image, lookup, hd]

theorem complete (h : Hash) (k : Key) (t : Tree) :
    verifyProofPath h k (root h t) (walk h k 0 t).reverse = lookup k 0 t := by
  obtain ⟨hp, hb⟩ := walk_length h k 0 t
  have hlen : ¬((walk h k 0 t).length = 0 ∨ (walk h k 0 t).length > 65) := by omega
  simp only [verifyProofPath, List.length_reverse, hlen, if_false, List.reverse_reverse, own_walk]

theorem image_on_walk (h : Hash) (k : Key) (d : Nat) (t : Tree) :
    image h t ∈ walk h k d t := by
  cases t <;> simp [walk, image]

theorem verified_head {h : Hash} {k : Key} {d : Nat} {t : Tree} {xs : List Node} {b : Blob}
    (nc : NoCollision h (walk h k d t) xs)
    (ok : verify h k d (root h t) xs = some b) :
    ∃ rest, xs = image h t :: rest := by
  cases xs with
  | nil => simp [verify] at ok
  | cons n ns =>
    by_cases eq : digest h n = root h t
    · have en := nc _ (image_on_walk h k d t) n (by simp) eq.symm
      exact ⟨ns, by rw [en]⟩
    · simp [verify, eq] at ok

/-- An accepted path agrees node for node with the tree's own walk
assuming no two distinct preimages on the two paths share a digest. -/
theorem path_binding {h : Hash} {k : Key} {d : Nat} {t : Tree} {xs : List Node} {b : Blob}
    (nc : NoCollision h (walk h k d t) xs)
    (ok : verify h k d (root h t) xs = some b) :
    xs = walk h k d t := by
  induction t generalizing xs d with
  | empty =>
    obtain ⟨rest, rfl⟩ := verified_head nc ok
    simp [verify, image, root] at ok
  | leaf p key =>
    obtain ⟨rest, rfl⟩ := verified_head nc ok
    simp [verify, image, root] at ok
    simp [walk, image, ok]
  | inner c ih =>
    obtain ⟨rest, rfl⟩ := verified_head nc ok
    by_cases hd : d < 64
    · have next : NoCollision h (walk h k (d+1) (c (selectBranch k d))) rest := by
        intro x hx y hy eq
        exact nc x (by rw [walk, if_pos hd]; exact List.mem_cons_of_mem _ hx)
          y (List.mem_cons_of_mem _ hy) eq
      have accepted : verify h k (d+1) (root h (c (selectBranch k d))) rest = some b := by
        simpa [verify, root, image, hd] using ok
      rw [walk, if_pos hd, ih _ next accepted]
    · simp [verify, image, root, hd] at ok

theorem sound {h : Hash} {k : Key} {t : Tree} {wire : List Node} {b : Blob}
    (nc : NoCollision h (walk h k 0 t) wire.reverse)
    (ok : verifyProofPath h k (root h t) wire = some b) :
    wire = (walk h k 0 t).reverse ∧ lookup k 0 t = some b := by
  unfold verifyProofPath at ok
  split at ok
  · contradiction
  · have eq := path_binding nc ok
    constructor
    · rw [← eq, List.reverse_reverse]
    · rw [← own_walk h, ← eq]
      exact ok

theorem swap_collision {h : Hash} {xs ys : List Node}
    (nc : NoCollision h xs ys) : NoCollision h ys xs := by
  intro y hy x hx eq
  exact (nc x hx y hy eq.symm).symm

/-- Root equality binds the result for any selected key, including absence.
Only the preimages on the two selected walks enter the assumption. -/
theorem lookup_binding {h : Hash} {k : Key} {s t : Tree}
    (nc : NoCollision h (walk h k 0 s) (walk h k 0 t))
    (same : root h s = root h t) : lookup k 0 s = lookup k 0 t := by
  have a := own_walk h k 0 s
  have b := own_walk h k 0 t
  cases hs : lookup k 0 s with
  | some value =>
    have eq := path_binding (swap_collision nc) (by rw [← same, a, hs] :
      verify h k 0 (root h t) (walk h k 0 s) = some value)
    rw [← hs, ← a, eq, same, b]
  | none =>
    cases ht : lookup k 0 t with
    | none => rfl
    | some value =>
      have eq := path_binding nc (by rw [same, b, ht] :
        verify h k 0 (root h s) (walk h k 0 t) = some value)
      rw [← ht, ← b, eq, ← same, a, hs]

/-- Collision reduction. No injectivity assumption on the hash function
is needed to exhibit the consequence of inconsistent lookups. -/
theorem unequal_lookups_force_collision {h : Hash} {k : Key} {s t : Tree}
    (same : root h s = root h t) (different : lookup k 0 s ≠ lookup k 0 t) :
    ∃ x ∈ walk h k 0 s, ∃ y ∈ walk h k 0 t, x ≠ y ∧ digest h x = digest h y := by
  apply Classical.byContradiction
  intro missing
  apply different
  apply lookup_binding _ same
  intro x hx y hy eq
  apply Classical.byContradiction
  intro distinct
  exact missing ⟨x, hx, y, hy, distinct, eq⟩

/-- An empty branch uses zero directly. If a nonempty node also has
zero digest, that alone is exceptional, even without two hash preimages. -/
def HashException (h : Hash) (x y : Node) : Prop :=
  (x ≠ .empty ∧ h (encode x) = zeroDigest) ∨
  (y ≠ .empty ∧ h (encode y) = zeroDigest) ∨
  (x ≠ .empty ∧ y ≠ .empty ∧ encode x ≠ encode y ∧ h (encode x) = h (encode y))

theorem hash_exception {h : Hash} {x y : Node}
    (diff : x ≠ y) (same : digest h x = digest h y) : HashException h x y := by
  have hn : ∀ n, n ≠ .empty → digest h n = h (encode n) := by
    intro n ne
    cases n <;> first | rfl | contradiction
  by_cases hx : x = .empty
  · subst x
    exact Or.inr (Or.inl ⟨Ne.symm diff, (hn y (Ne.symm diff)).symm.trans same.symm⟩)
  by_cases hy : y = .empty
  · subst y
    exact Or.inl ⟨diff, (hn x diff).symm.trans same⟩
  rw [hn x hx, hn y hy] at same
  exact Or.inr (Or.inr ⟨hx, hy, fun eq => diff (encode_injective eq), same⟩)

/-- If equal roots have different lookup results, the two actual walks
exhibit a collision on distinct byte strings or a nonempty hash of zero. -/
theorem binding_reduction {h : Hash} {k : Key} {s t : Tree}
    (same : root h s = root h t) (diff : lookup k 0 s ≠ lookup k 0 t) :
    ∃ x ∈ walk h k 0 s, ∃ y ∈ walk h k 0 t, HashException h x y := by
  obtain ⟨x, hx, y, hy, ne, eq⟩ := unequal_lookups_force_collision same diff
  exact ⟨x, hx, y, hy, hash_exception ne eq⟩

theorem false_proof_reduction {h : Hash} {k : Key} {t : Tree} {wire : List Node} {b : Blob}
    (ok : verifyProofPath h k (root h t) wire = some b)
    (diff : lookup k 0 t ≠ some b) :
    ∃ x ∈ walk h k 0 t, ∃ y ∈ wire, HashException h x y := by
  apply Classical.byContradiction
  intro missing
  apply diff
  have nc : NoCollision h (walk h k 0 t) wire.reverse := by
    intro x hx y hy eq
    apply Classical.byContradiction
    intro ne
    exact missing ⟨x, hx, y, List.mem_reverse.mp hy, hash_exception ne eq⟩
  exact (sound nc ok).2

/-- The terminal key and payload are fixed by acceptance, for every
hash function, including degenerate constant hash functions. -/
theorem verified_leaf {h : Hash} {k : Key} {d : Nat} {expected : Digest}
    {xs : List Node} {b : Blob} (ok : verify h k d expected xs = some b) :
    ∃ pre, xs = pre ++ [.leaf b k] := by
  induction xs generalizing d expected with
  | nil => simp [verify] at ok
  | cons n ns ih =>
    rw [verify.eq_def] at ok
    dsimp only at ok
    split at ok
    · contradiction
    cases n with
    | empty => contradiction
    | leaf p key =>
      simp at ok
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ok
      exact ⟨[], rfl⟩
    | inner hashes =>
      simp at ok
      obtain ⟨_, hnext⟩ := ok
      obtain ⟨pre, eq⟩ := ih hnext
      exact ⟨.inner hashes :: pre, by rw [eq]; rfl⟩

theorem wire_shape {h : Hash} {k : Key} {expected : Digest} {wire : List Node} {b : Blob}
    (ok : verifyProofPath h k expected wire = some b) :
    (1 ≤ wire.length ∧ wire.length ≤ 65) ∧ wire.head? = some (.leaf b k) := by
  unfold verifyProofPath at ok
  split at ok
  · contradiction
  · obtain ⟨pre, hpath⟩ := verified_leaf ok
    refine ⟨by omega, ?_⟩
    rw [← List.reverse_reverse wire, hpath]
    simp
end

#print axioms select_bounds
#print axioms byte_reconstruction
#print axioms key_binding
#print axioms ofFn_unique
#print axioms chunks_unique
#print axioms child_width
#print axioms encode_injective
#print axioms walk_length
#print axioms own_walk
#print axioms complete
#print axioms image_on_walk
#print axioms verified_head
#print axioms path_binding
#print axioms sound
#print axioms swap_collision
#print axioms lookup_binding
#print axioms unequal_lookups_force_collision
#print axioms hash_exception
#print axioms binding_reduction
#print axioms false_proof_reduction
#print axioms verified_leaf
#print axioms wire_shape

end XRPL.SHAMap
