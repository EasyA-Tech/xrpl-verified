import DirectoryOverlay
import DirectoryTyped

/-! The same SHA-512Half root answers both the order lookup and
    every read in the forward directory scan. -/
namespace XRPL.DirectoryProof
open DirectoryOverlay
open DirectoryChain (Dir Page)
open DirectoryBuild (Metadata)
open DirectoryBook (Table project)
open SHAMap (Tree Blob root walk lookup verifyProofPath)

def Apart (D : OfferState.Scope) (ss : List Slot) :=
  ∀ s ∈ ss, ∀ k, D.keys k → address s ≠ OfferIndex.digest k

noncomputable def typed (t : Tree) (d : Dir) (i : Nat) :=
  let key := address (d,i)
  (verifyProofPath SHAHalf.hash key (root SHAHalf.hash t)
    (walk SHAHalf.hash key 0 t).reverse).bind (fun bs => DirectoryTyped.recover d (bs.map Fin.val))

noncomputable def build (ks : List OfferCancel.Key) (st : OfferStore.Stamp)
    (es : List OfferBook.Event) (ss : List Slot) (m : Stamp) (b : Table) :=
  write b m (OfferStore.save ks st OfferState.empty .empty es) ss

variable {D : OfferState.Scope} {b : Table} {ss : List Slot} {m : Stamp} {d : Dir}
  {es : List OfferBook.Event} {k : OfferCancel.Key} {ks : List OfferCancel.Key}
  {st : OfferStore.Stamp} {t : Tree} {i : Nat} {p : Page}

theorem metadata (done : OfferProof.Completed D es b) (ok : Mutation.canonical t)
    (sep : Distinct ss) (size : Sized ss m) (mem : (d,i) ∈ ss)
    (hit : DirectoryChain.read (b d) i = some p) :
    typed (write b m t ss) d i = some (p,DirectoryTyped.normalize p (m (d,i))) := by
  simp only [typed,SHAMap.complete,inside ok sep mem,payload,cell,hit]
  have bytes : (encode d (m (d,i)) p).map Fin.val =
      DirectoryRecord.encode (DirectoryBuild.build d p (m (d,i))) :=
    TxMap.bytes_exact (DirectoryRecord.bytes _)
  change DirectoryTyped.recover d ((encode d (m (d,i)) p).map Fin.val) = _
  rw [bytes]
  exact DirectoryTyped.recover_build (size _ mem) (DirectoryRange.fits done hit)

theorem frame (ok : OfferStore.Linked D s t) (disjoint : Apart D ss)
    (mem : D.keys k) : OfferStore.recover (write b m t ss) k = s.orders k := by
  rw [OfferStore.recover,SHAMap.complete,outside ok.1 (fun i h => disjoint i h k mem)]
  exact (ok.2 k mem).1

theorem order (done : OfferProof.Completed D es b) (cover : OfferStore.Covers D ks)
    (fit : OfferStore.Width st es) (disjoint : Apart D ss)
    (mem : D.keys k) :
    OfferStore.recover (build ks st es ss m b) k = (OfferBook.run OfferState.empty es).orders k :=
  frame (OfferStore.completed done cover fit) disjoint mem

theorem combined (done : OfferProof.Completed D es b) (cover : OfferStore.Covers D ks)
    (fit : OfferStore.Width st es) (disjoint : Apart D ss) (sep : Distinct ss)
    (size : Sized ss m) (all : Covered ss b d) (fuel : Nat) (enough : (b d).pages.length ≤ fuel)
    (mem : D.keys k) :
    let tree := build ks st es ss m b
    Mutation.canonical tree ∧
    DirectoryScan.scan (recover tree d) fuel = some (DirectoryLinks.entries (b d)) ∧
    (OfferIndex.number k ∈ DirectoryLinks.entries (b d) ↔
      ∃ o, OfferStore.recover tree k = some o ∧
        ∃ q ∈ OfferCancel.refs o.row, DirectoryBook.dir q = d) ∧
    (∀ o, OfferStore.recover tree k = some o → ∃ e, OfferProof.Explained es k o e) := by
  have valid := OfferStore.completed done cover fit
  have agree := order (m := m) done cover fit disjoint mem
  refine ⟨canonical valid.1,?_,?_,?_⟩
  · exact (scan done valid.1 sep size all fuel).trans (if_pos enough)
  · rw [agree]
    exact OfferProof.walk_iff done mem d
  · intro o hit
    rw [agree] at hit
    exact OfferProof.origin done hit


end XRPL.DirectoryProof
