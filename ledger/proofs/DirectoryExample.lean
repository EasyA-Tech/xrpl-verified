import DirectoryMember

/-! The hybrid directory metadata matches the pricing data used to
    derive both book addresses. Only page zero is used in this trace. -/
namespace XRPL.DirectoryExample
open DirectoryOverlay
open DirectoryMember
open DirectoryChain (Dir)
open DirectoryBook (Table project)
open OfferDemo
open OfferTrace (coverage widths stamp)
open OfferBook (run step)
open OfferState (empty)

def Matches (d : Dir) (m : DirectoryBuild.Metadata) :=
  match d,m.book with
  | .owner _,none => True
  | .book r,some b => OfferBookKey.directory b.pays b.gets b.domain b.rate = r
  | _,_ => False

set_option maxRecDepth 8192
theorem primaryPrice : OfferBookKey.directory OfferExample.pays.asset OfferExample.gets.asset
    (some CredScenario.doc) quality = primary := rfl
theorem secondaryPrice : OfferBookKey.directory OfferExample.pays.asset OfferExample.gets.asset
    none quality = secondary := rfl
theorem sized (sep : Separate) : Sized slots info ∧ ∀ i ∈ slots, Matches i.1 (info i) := by
  have h := (DirectoryVectors.good DirectoryVectors.primary (by
    exact List.mem_cons_of_mem _ List.mem_cons_self)).1
  have g := (DirectoryVectors.good DirectoryVectors.secondary (by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
  rw [first] at h
  rw [second] at g
  have ne : secondary ≠ primary := Ne.symm sep
  constructor
  · intro i hi
    simp only [slots,dirs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · simp only [info,if_true]; exact h
    · simp only [info,if_neg ne]; exact g
    decide
  · intro i hi
    simp only [slots,dirs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · simp only [info,if_true,Matches,DirectoryVectors.market]; exact primaryPrice
    · simp only [info,if_neg ne,Matches,DirectoryVectors.market]; exact secondaryPrice
    trivial

variable {b : Table} {es : List OfferBook.Event} {d : Dir} {i p : Nat}

theorem only (done : OfferProof.Completed scope es b) (hit : i ∈ (b d).indexes p) :
    i = OfferIndex.number slot := by
  have h : i ∈ project b (d.ref p) := by
    rw [project,(DirectoryBook.parts d p).1,(DirectoryBook.parts d p).2]
    exact hit
  obtain ⟨k,_,e,rfl,_⟩ := DirectoryRange.owner done h
  exact congrArg OfferIndex.number (show k = slot from e)

theorem small (done : OfferProof.Completed scope es b)
    (root : ∀ p, OfferIndex.number slot ∈ project b (d.ref p) → p = 0) :
    (b d).pages = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p mem
  have v := (OfferProof.facts done).2.2.1 d
  have nz := Nat.ne_of_gt (v.width _ mem).1
  obtain ⟨i,hit⟩ := List.exists_mem_of_ne_nil _ ((v.present p nz).mp mem)
  apply nz
  apply root
  rw [project,(DirectoryBook.parts d p).1,(DirectoryBook.parts d p).2,← only done hit]
  exact hit

theorem read (done : OfferProof.Completed scope es b) (zero : (b d).pages = []) :
    DirectoryLinks.entries (b d) = (b d).indexes 0 := by
  have v := (OfferProof.facts done).2.2.1 d
  rw [DirectoryLinks.entries,zero]
  cases e : (b d).alive with
  | true => simp [DirectoryLinks.walk]
  | false => simp [(v.absent e).2]

theorem single (done : OfferProof.Completed scope es b)
    (hit : OfferIndex.number slot ∈ (b d).indexes 0) :
    (b d).indexes 0 = [OfferIndex.number slot] := by
  have good := (((OfferProof.facts done).2.2.1 d).capacity 0).1
  cases e : (b d).indexes 0 with
  | nil => rw [e] at hit; contradiction
  | cons a l =>
    have head := only done (d := d) (p := 0) (i := a) (by rw [e]; exact List.mem_cons_self)
    rw [e] at good
    have tail : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x mem
      have eq := only done (d := d) (p := 0) (i := x) (by rw [e]; exact List.mem_cons_of_mem _ mem)
      exact (List.nodup_cons.mp good).1 (by rw [head,← eq]; exact mem)
    rw [tail,head]

end XRPL.DirectoryExample
