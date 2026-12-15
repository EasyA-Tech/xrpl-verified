import BookSnapshot

/-! Under address-range separation and page coverage, derived successor
    keys include every nonempty price level. Empty roots are harmless. -/
namespace XRPL.BookRange
open BookSnapshot
open BookTip (Cursor candidates eligible_iff)
open DirectoryChain (Dir)
open DirectoryLinks (entries)
open DirectoryOverlay (recover address)
variable {v : Data} {s : Cursor} {r fuel : Nat}

set_option maxRecDepth 8192

theorem candidate (ok : Valid v) (h : Range v s fuel) (mem : r ∈ candidates s (view v fuel)) :
    Between s r ∧ Root v r := by
  obtain ⟨hit,lo,hi⟩ := eligible_iff.mp mem
  refine ⟨⟨lo,hi⟩,?_⟩
  change r ∈ MapWalk.keys (tree v) at hit
  rcases MapSupport.source ok.width hit with ⟨k,kMem,rfl⟩|⟨q,qMem,rfl⟩
  · exact (h.offers k kMem ⟨lo,hi⟩).elim
  unfold Root
  rw [← h.pages q qMem ⟨lo,hi⟩]
  exact qMem

theorem included (ok : Valid v) (h : Range v s fuel) (within : Between s r) (live : Live v r) :
    r ∈ candidates s (view v fuel) := by
  have root := h.complete r within live
  have active : (book v r).alive = true := by
    cases a : (book v r).alive with
    | true => rfl
    | false => exact (live (by simp [entries,a])).elim
  have hit := page ok root
  rw [DirectoryChain.read,if_pos ⟨active,Or.inl rfl⟩,DirectoryOverlay.verified] at hit
  obtain ⟨bytes,present,_⟩ := Option.bind_eq_some.mp hit
  have found := (MapKeys.digest (valid ok)).mpr ⟨bytes,present⟩
  rw [MapSupport.number _ (ok.width _ root).1] at found
  exact eligible_iff.mpr ⟨found,within⟩

theorem agrees (ok : Valid v) (h : Range v s fuel) (mem : r ∈ candidates s (view v fuel)) :
    DirectoryChain.Valid (book v r) ∧
    DirectoryScan.Agrees (book v r) (recover (tree v) (.book r)) ∧
    (book v r).pages.length ≤ fuel := by
  obtain ⟨a,b⟩ := candidate ok h mem
  exact ⟨(OfferProof.facts ok.done).2.2.1 _,fun i g => page ok (h.cover r a b i g),h.budget r a b⟩

theorem nonempty (ok : Valid v) (h : Range v s fuel) (mem : r ∈ candidates s (view v fuel)) :
    BookTip.Nonempty (view v fuel) r ↔ Live v r := by
  obtain ⟨a,b,c⟩ := agrees ok h mem
  exact BookTipPage.exists_hit a b c r

theorem exists_iff (ok : Valid v) (h : Range v s fuel) :
    (BookTip.step s (view v fuel)).found = true ↔ ∃ r, Between s r ∧ Live v r := by
  rw [BookTipBest.found_iff]
  constructor
  · rintro ⟨k,hit,ne⟩
    exact ⟨k,(candidate ok h hit).1,(nonempty ok h hit).mp ne⟩
  · rintro ⟨k,within,live⟩
    have mem := included ok h within live
    exact ⟨k,mem,(nonempty ok h mem).mpr live⟩

end XRPL.BookRange
