import OfferCodec

/-! Replay changed Offer cells on a canonical SHAMap. The finite key list
    covers the read scope. A metadata stamp is supplied for every commit. -/
namespace XRPL.OfferStore
open OfferState OfferBook OfferCodec
open OfferCancel (Key)
open OfferIndex (digest)
open SHAMap (Tree Blob lookup verifyProofPath walk root)

def payload (m : Meta) (o : Order) := TxMap.bytes (OfferRecord.encode (record m o))
def decode (k : Key) (b : Blob) : Option Order := do
  let o ← OfferRecord.decode (b.map Fin.val)
  if (o.order.row.account,o.order.row.sequence) = k then some o.order else none

noncomputable def recover (t : Tree) (k : Key) :=
  (verifyProofPath SHAHalf.hash (digest k) (root SHAHalf.hash t)
    (walk SHAHalf.hash (digest k) 0 t).reverse).bind (decode k)

def Represents (t : Tree) (s : State) (k : Key) :=
  (lookup (digest k) 0 t).bind (decode k) = s.orders k ∧
  (s.orders k = none → lookup (digest k) 0 t = none)

def Linked (D : Scope) (s : State) (t : Tree) :=
  Mutation.canonical t ∧ ∀ k, D.keys k → Represents t s k

noncomputable def patch (s u : State) (m : Meta) (t : Tree) (k : Key) : Tree :=
  if u.orders k = s.orders k then t
  else Mutation.assign (digest k) ((u.orders k).map (payload m)) 0 t

noncomputable def write (s u : State) (m : Meta) (t : Tree) (ks : List Key) :=
  ks.foldl (patch s u m) t

abbrev Stamp := Event → Meta

noncomputable def save (ks : List Key) (st : Stamp) (s : State) (t : Tree) :
    List Event → Tree
  | [] => t
  | a::es => save ks st (step s a) (write s (step s a) (st a) t ks) es

def Covers (D : Scope) (ks : List Key) := ∀ k, k ∈ ks ↔ D.keys k
def Width (st : Stamp) (es : List Event) := ∀ a ∈ es, Bounded a ∧ Words (st a)

variable {s u : State} {D : Scope} {m : Meta} {t : Tree} {k j : Key} {o : Order}
  {ks : List Key} {es : List Event} {st : Stamp}

theorem first (D : Scope) : Linked D empty .empty :=
  ⟨Mutation.empty_canonical,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩

theorem roundtrip (keyed : Valid k o) (fit : Fits o) (w : Words m) :
    decode k (payload m o) = some o := by
  have eq : (payload m o).map Fin.val = OfferRecord.encode (record m o) :=
    TxMap.bytes_exact (OfferRecord.bytes _)
  rw [decode,eq,OfferRecord.decode_encode (fit m w)]
  simp only [Option.bind_eq_bind,Option.some_bind,record,if_pos keyed.1]

theorem canonical (ct : Mutation.canonical t) : Mutation.canonical (patch s u m t k) := by
  unfold patch
  split
  · exact ct
  exact Mutation.write_canonical ct _ _

theorem other (ct : Mutation.canonical t) (ne : digest k ≠ digest j) :
    lookup (digest j) 0 (patch s u m t k) = lookup (digest j) 0 t := by
  unfold patch
  split
  · rfl
  rw [(Mutation.write ct.1 _ _).2,if_neg ne]

theorem bind_some {f : Order → Blob} {a : Order} :
    ((some a).map f).bind (decode k) = decode k (f a) := rfl

theorem change (ct : Mutation.canonical t) (valid : Sound D u) (ok : Packed u)
    (w : Words m) (mem : D.keys k)
    (previous : Represents t s k ∨ Represents t u k) : Represents (patch s u m t k) u k := by
  unfold patch
  split
  · next same =>
    rcases previous with old | done
    · unfold Represents
      rw [same]
      exact old
    exact done
  unfold Represents
  rw [(Mutation.write ct.1 _ _).2,if_pos rfl]
  cases hit : u.orders k with
  | none => exact ⟨rfl,fun _ => rfl⟩
  | some o =>
    rw [bind_some]
    exact ⟨roundtrip ((valid.2 _ mem).1 o hit) (ok k _ hit) w,by simp⟩

theorem updated (ct : Mutation.canonical t) (valid : Sound D u) (ok : Packed u)
    (w : Words m) (mem : D.keys k) (scope : ∀ j ∈ ks, D.keys j)
    (previous : Represents t s k ∨ Represents t u k)
    (hit : k ∈ ks ∨ Represents t u k) : Represents (write s u m t ks) u k := by
  induction ks generalizing t with
  | nil => exact hit.resolve_left (by simp)
  | cons j js ih =>
    obtain ⟨inScope,rest⟩ := List.forall_mem_cons.mp scope
    by_cases eq : j = k
    · subst j
      have done := change ct valid ok w mem previous
      exact ih (canonical ct) rest (.inr done) (.inr done)
    have diff : digest j ≠ digest k := fun same =>
      eq (D.apart j k inScope mem (OfferIndex.number_iff.mpr same))
    apply ih (t := patch s u m t j) (canonical ct) rest
    · unfold Represents
      rw [other ct diff]
      exact previous
    unfold Represents
    rw [other ct diff]
    simpa only [List.mem_cons,Ne.symm eq,false_or] using hit

theorem write_ok (ct : Mutation.canonical t) : Mutation.canonical (write s u m t ks) := by
  induction ks generalizing t with
  | nil => exact ct
  | cons k ks ih => exact ih (canonical ct)

theorem history (old : Linked D s t) (good : Sound D s) (packed : Packed s)
    (cover : Covers D ks) (ad : Ready D s es) (v : Width st es) :
    Linked D (run s es) (save ks st s t es) := by
  induction es generalizing s t with
  | nil => exact old
  | cons a es ih =>
    obtain ⟨⟨input,w⟩,more⟩ := List.forall_mem_cons.mp v
    have valid := OfferBook.preserved good ad.1
    have enc := OfferCodec.preserved packed input
    rw [save]
    refine ih (s := step s a) ⟨write_ok old.1,?_⟩ valid enc ad.2 more
    intro k mem
    exact updated old.1 valid enc w mem (fun j m => (cover j).mp m)
      (.inl (old.2 _ mem)) (.inl ((cover k).mpr mem))

theorem recovered (z : Linked D s t) (mem : D.keys k) : recover t k = s.orders k := by
  rw [recover,SHAMap.complete]
  exact (z.2 _ mem).1

theorem vacant (z : Linked D s t) (mem : D.keys k) :
    lookup (digest k) 0 t = none ↔ s.orders k = none := by
  refine ⟨fun h => ?_,(z.2 _ mem).2⟩
  rw [← (z.2 _ mem).1,h]
  rfl

theorem completed {b : DirectoryBook.Table}
    (done : OfferProof.Completed D es b) (cover : Covers D ks) (v : Width st es) :
    Linked D (run empty es) (save ks st empty .empty es) :=
  history (first D) (initial D) empty_ok cover (OfferProof.facts done).1 v

theorem combined {b : DirectoryBook.Table} (done : OfferProof.Completed D es b)
    (cover : Covers D ks) (v : Width st es) (mem : D.keys k)
    (hit : recover (save ks st empty .empty es) k = some o) :
    Mutation.canonical (save ks st empty .empty es) ∧
    (∃ e, OfferProof.Explained es k o e) ∧
    (∀ p, OfferIndex.number k ∈ DirectoryBook.project b p ↔ p ∈ OfferCancel.refs o.row) ∧
    (∀ d, OfferIndex.number k ∈ DirectoryLinks.entries (b d) ↔
      ∃ p ∈ OfferCancel.refs o.row, DirectoryBook.dir p = d) ∧
    (∀ d n, (DirectoryBook.project b (.book d n)).Sublist
      (OfferFIFO.arrivals empty (.book d n) es)) := by
  have z := completed done cover v
  rw [recovered z mem] at hit
  exact ⟨z.1,(OfferProof.combined done mem hit).2⟩


end XRPL.OfferStore
