import BookChoice
import DirectoryCycle

/-! Every in-range root in either hybrid snapshot has complete coverage.
    The only non-book addresses to exclude are the owner and the order. -/
namespace XRPL.BookTrial
open OfferDemo (slot scope primary secondary value)
open OfferTrace (stamp both)
open DirectoryMember (DistinctWords slots info)
open DirectoryBook (Table project)
open BookSnapshot (Data Between Valid Root Range Live)
open DirectoryChain (Dir)
open OfferIndex (number owner)
open SHAMap (Tree)

def data (es : List OfferBook.Event) (b : Table) : Data :=
  ⟨scope,[slot],es,stamp,slots,info,b⟩

def Clean (s : BookTip.Cursor) :=
  ¬ Between s (owner 42) ∧ ¬ Between s (number slot)

def Pattern (b : Table) :=
  ∀ r q, number slot ∈ project b (.book r q) → (r = primary ∨ r = secondary) ∧ q = 0

variable {t : Tree} {s : BookTip.Cursor} {es : List OfferBook.Event} {b : Table}
set_option maxRecDepth 8192

theorem valid (test : DistinctWords) (done : OfferProof.Completed scope es b)
    (width : OfferStore.Width stamp es) : Valid (data es b) := by
  obtain ⟨a,c,d⟩ := DirectoryMember.apart test
  exact ⟨done,OfferTrace.coverage,width,d,c,(DirectoryExample.sized a).1⟩

theorem small (done : OfferProof.Completed scope es b) (spec : Pattern b) (r : Nat) :
    (b (.book r)).pages = [] :=
  DirectoryExample.small done (fun q h => (spec r q h).2)

theorem live (done : OfferProof.Completed scope es b) (spec : Pattern b) (r : Nat) :
    Live (data es b) r ↔ number slot ∈ project b (.book r 0) := by
  change DirectoryLinks.entries (b (.book r)) ≠ [] ↔
    number slot ∈ (b (.book r)).indexes 0
  rw [DirectoryExample.read done (small done spec r)]
  constructor
  · intro ne
    obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ ne
    rw [← DirectoryExample.only done h]
    exact h
  intro hit e
  rw [e] at hit
  exact List.not_mem_nil hit

theorem range (done : OfferProof.Completed scope es b) (spec : Pattern b)
    (safe : Clean s) : Range (data es b) s 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k h
    obtain rfl := List.mem_singleton.mp h
    exact safe.2
  · intro q h inside
    simp only [data,slots,DirectoryMember.dirs,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · rfl
    · rfl
    exact (safe.1 inside).elim
  · intro r _ h
    rcases (spec r 0 ((live done spec r).mp h)).1 with rfl|rfl
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro r _ root q h
    change q = 0 ∨ q ∈ (b (.book r)).pages at h
    rw [small done spec r] at h
    obtain rfl := h.resolve_right List.not_mem_nil
    exact root
  · intro r _ _
    change (b (.book r)).pages.length ≤ 0
    rw [small done spec r]
    exact Nat.le_refl 0

end XRPL.BookTrial
