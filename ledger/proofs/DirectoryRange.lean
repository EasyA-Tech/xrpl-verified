import DirectoryScan
import DirectoryIndexes
import OfferProof

/-! Every index in a completed replay is a scoped offer identifier, and
    every fetched page has bounded links and a bounded index vector. -/
namespace XRPL.DirectoryRange
open DirectoryChain
open DirectoryBook (Table project)
open OfferBook (Event Ready OK)
open OfferCancel (Key Ref)
open OfferIndex (number)

def Owned (D : OfferState.Scope) (s : OfferState.State) :=
  ∀ p i, i ∈ s.pages p → ∃ k, D.keys k ∧ number k = i

variable {D : OfferState.Scope} {s : OfferState.State} {b : Table} {d : Dir}
  {p i : Nat} {es : List Event} {a : Event} {v : Page}

theorem initial (D : OfferState.Scope) : Owned D OfferState.empty := by
  simp [Owned,OfferState.empty,OfferPages.empty]

theorem preserved (good : OfferState.Sound D s) (scope : Owned D s) (ok : OK D s a) :
    Owned D (OfferBook.step s a) := by
  have before : Owned D (OfferBook.base s a) := by
    intro p x h
    exact scope p x (((OfferBook.prestate good ok.1).2.2 p).subset h)
  cases h : OfferBook.put s a with
  | none => rw [OfferBook.step,h]; exact before
  | some e =>
    intro p x hit
    simp only [OfferBook.step,h,OfferState.place,OfferPages.added] at hit
    rcases hit with old|⟨_,same⟩
    · exact before _ _ old
    exact ⟨_,(ok.2 _ h).1,same.symm⟩

theorem history (good : OfferState.Sound D s) (scope : Owned D s) (ok : Ready D s es) :
    Owned D (OfferBook.run s es) := by
  induction es generalizing s with
  | nil => exact scope
  | cons a es ih =>
    exact ih (OfferBook.preserved good ok.1) (preserved good scope ok.1) ok.2

theorem owner (done : OfferProof.Completed D es b) (hit : i ∈ project b (d.ref p)) :
    ∃ k o, D.keys k ∧ number k = i ∧
      (OfferBook.run OfferState.empty es).orders k = some o ∧ d.ref p ∈ OfferCancel.refs o.row := by
  obtain ⟨ok,_,_,same⟩ := OfferProof.facts done
  have h := hit
  rw [same] at h
  obtain ⟨k,cov,num⟩ := history (OfferState.initial _) (initial _) ok _ _ h
  rw [← num] at hit
  obtain ⟨o,live,placed⟩ := (OfferProof.page_iff done cov).mp hit
  exact ⟨k,o,cov,num,live,placed⟩

theorem link_width {w : State} (ok : Valid w) (h : p = 0 ∨ p ∈ w.pages) :
    previous w p < 256^8 ∧ next w p < 256^8 := by
  have frontOK (xs : List Nat) (sub : xs ⊆ w.pages) : front xs < 256^8 := by
    cases xs with
    | nil => decide
    | cons a l => exact (ok.width a (sub List.mem_cons_self)).2
  have backOK (xs : List Nat) (sub : xs ⊆ w.pages) : back xs < 256^8 := by
    cases g : xs.getLast? with
    | none => rw [back,g]; decide
    | some a =>
      rw [back,g]
      exact (ok.width a (sub (List.mem_of_getLast? g))).2
  rcases h with rfl|h
  · exact ⟨backOK _ (List.Subset.refl _),frontOK _ (List.Subset.refl _)⟩
  obtain ⟨xs,ys,cut⟩ := List.mem_iff_append.mp h
  obtain ⟨_,_,_,fwd,rev⟩ := DirectoryLinks.around ok cut
  rw [fwd,rev]
  exact ⟨backOK xs (by rw [cut]; exact List.subset_append_left _ _),
    frontOK ys (by rw [cut]; intro x hx; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))⟩

theorem fits (done : OfferProof.Completed D es b)
    (found : DirectoryChain.read (b d) p = some v) :
    v.prev < 256^8 ∧ v.next < 256^8 ∧ DirectoryIndexes.Valid v.indexes := by
  have valid := (OfferProof.facts done).2.2.1 d
  rw [DirectoryChain.read] at found
  split at found
  · next h =>
    cases found
    have bounds := link_width valid h.2
    refine ⟨bounds.1,bounds.2,(valid.capacity p).2,?_⟩
    intro x hit
    have mem : x ∈ project b (d.ref p) := by
      rw [project,(DirectoryBook.parts d p).1,(DirectoryBook.parts d p).2]
      exact hit
    obtain ⟨k,_,_,rfl,_⟩ := owner done mem
    exact OfferIndex.width k
  contradiction


end XRPL.DirectoryRange
