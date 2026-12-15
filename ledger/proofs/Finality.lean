import Consensus
import SHAMap

/- XRPL 3.5.0, LedgerHeader.cpp. Only the hash preimage, excluding any appended
   cached hash. Scalar widths are those on the wire. -/
namespace XRPL.Finality
open XRPL.SHAMap XRPL.Consensus

abbrev Byte := Fin 256

def be : Nat → Nat → Blob
  | 0, _ => []
  | n+1, x => be n (x/256) ++ [⟨x%256, by omega⟩]

@[simp] theorem be_len (n x : Nat) : (be n x).length = n := by
  induction n generalizing x <;> simp_all [be]

theorem be_unique {n x y : Nat} (hx : x < 256^n) (hy : y < 256^n)
    (eq : be n x = be n y) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hx hy
    rw [be, be] at eq
    obtain ⟨hi,lo⟩ := List.append_inj eq (by simp)
    have q := ih (x:=x/256) (y:=y/256) (by omega) (by omega) hi
    simp [Fin.ext_iff] at lo
    omega

structure Header where
  seq : Fin (256^4)
  drops : Fin (256^8)
  parent : Digest
  txs : Digest
  state : Digest
  prior : Fin (256^4)
  time : Fin (256^4)
  resolution : Byte
  flags : Byte

def preimage (x : Header) : Blob :=
  76 :: 87 :: 82 :: 0 ::
  (be 4 x.seq.val ++ (be 8 x.drops.val ++ (List.ofFn x.parent ++
  (List.ofFn x.txs ++ (List.ofFn x.state ++ (be 4 x.prior.val ++
  (be 4 x.time.val ++ [x.resolution, x.flags])))))))

theorem fixed_width (x : Header) : (preimage x).length = 122 := by
  simp [preimage]

theorem header_unique {x y : Header} (eq : preimage x = preimage y) : x = y := by
  simp only [preimage,List.cons.injEq,true_and] at eq
  obtain ⟨s,eq⟩ := List.append_inj eq (by simp)
  obtain ⟨d,eq⟩ := List.append_inj eq (by simp)
  obtain ⟨p,eq⟩ := List.append_inj eq (by simp)
  obtain ⟨t,eq⟩ := List.append_inj eq (by simp)
  obtain ⟨a,eq⟩ := List.append_inj eq (by simp)
  obtain ⟨u,eq⟩ := List.append_inj eq (by simp)
  obtain ⟨v,eq⟩ := List.append_inj eq (by simp)
  have hs := Fin.ext (be_unique x.seq.isLt y.seq.isLt s)
  have hd := Fin.ext (be_unique x.drops.isLt y.drops.isLt d)
  have hp := ofFn_unique p
  have ht := ofFn_unique t
  have ha := ofFn_unique a
  have hu := Fin.ext (be_unique x.prior.isLt y.prior.isLt u)
  have hv := Fin.ext (be_unique x.time.isLt y.time.isLt v)
  cases x; cases y
  simp_all only [List.cons.injEq,Header.mk.injEq,true_and, and_true]

/-- A numeric ledger identifier encodes all 32 digest bytes, most significant first. -/
def number (xs : Blob) : Nat := xs.foldl (fun acc b => acc*256 + b.val) 0

theorem number_aux (xs ys : Blob) (len : xs.length = ys.length) (m n : Nat)
    (eq : xs.foldl (fun acc b => acc*256 + b.val) m =
          ys.foldl (fun acc b => acc*256 + b.val) n) : m = n ∧ xs = ys := by
  induction xs generalizing ys m n with
  | nil =>
    cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.foldl_cons] at eq
      obtain ⟨e,rfl⟩ := ih ys len _ _ eq
      have : a = b := Fin.ext (by omega)
      exact ⟨by omega, by rw [this]⟩

def ledgerID (h : Hash) (x : Header) := number (List.ofFn (h (preimage x)))

theorem id_binding {h : Hash} {x y : Header}
    (same : ledgerID h x = ledgerID h y)
    (collisionFree : h (preimage x) = h (preimage y) → preimage x = preimage y) :
    x = y := by
  apply header_unique
  apply collisionFree
  apply ofFn_unique
  exact (number_aux _ _ (by simp) 0 0 same).2

/-- Compose the same-sequence quorum proof, the fixed-width header and the
    state tree. Collision assumptions are local to two headers and two walks. -/
theorem validated_lookup {V : Type} {u : Roster V} {l r a b f : V → Bool}
    {q₁ q₂ e : Nat} {hist : V → Gate} {start : V → Nat}
    {h : Hash} {x y : Header} {s t : Tree} {k : Key}
    (ov : Overlap u l r f q₁ q₂) (ha : Meets u l a q₁) (hb : Meets u r b q₂)
    (run : ∀ v ∈ u.keys, f v = false → Reachable e (hist v))
    (sequenceEq : x.seq = y.seq)
    (authA : Authentic u l a f hist start e x.seq.val (ledgerID h x))
    (authB : Authentic u r b f hist start e y.seq.val (ledgerID h y))
    (rootA : x.state = root h s) (rootB : y.state = root h t)
    (headers : h (preimage x) = h (preimage y) → preimage x = preimage y)
    (nodes : NoCollision h (walk h k 0 s) (walk h k 0 t)) :
    x = y ∧ lookup k 0 s = lookup k 0 t := by
  rw [← sequenceEq] at authB
  have eq := id_binding (validation_agreement ov ha hb run authA authB) headers
  exact ⟨eq, lookup_binding nodes (by rw [← rootA, ← rootB, eq])⟩

/-- A tip and its predecessors, in reverse chronological order.
    This predicate only checks linkage and exact succession. -/
def linked (h : Hash) (child : Header) : List Header → Prop
  | [] => True
  | p :: older =>
    child.parent = h (preimage p) ∧ child.seq.val = p.seq.val + 1 ∧ linked h p older

/-- Equal-length, hash-linked histories agree all the way back from a
    common tip if the hash is collision-free on the compared preimages. -/
theorem history_binding {h : Hash} {x y : Header} {xs ys : List Header}
    (same : x = y) (len : xs.length = ys.length)
    (left : linked h x xs) (right : linked h y ys)
    (free : ∀ p ∈ xs, ∀ q ∈ ys, h (preimage p) = h (preimage q) →
      preimage p = preimage q) : xs = ys := by
  induction xs generalizing x y ys with
  | nil => cases ys <;> simp_all
  | cons p xs ih =>
    cases ys with
    | nil => simp at len
    | cons q ys =>
      rw [linked] at left right
      have hashes : h (preimage p) = h (preimage q) := by
        rw [← left.1, ← right.1, same]
      have e := header_unique (free p (by simp) q (by simp) hashes)
      have tl := ih e (by simpa using len) left.2.2 right.2.2
        (fun a ha b hb => free a (by simp [ha]) b (by simp [hb]))
      rw [e,tl]

#print axioms history_binding
#print axioms header_unique
#print axioms id_binding
#print axioms validated_lookup
end XRPL.Finality
