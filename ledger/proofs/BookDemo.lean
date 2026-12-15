import BookBounds

/-! Given the four-key range check, the public and permissioned
    searches find the same order, and both fail after its withdrawal. -/
namespace XRPL.BookDemo
open BookSnapshot (Between Valid Range Live view)
open BookBounds (start root checked)
open BookTrial (Pattern data)
open DirectoryBook (Table project)
open OfferDemo (primary secondary slot scope value)
open OfferIndex (number)
open OfferTrace (both)
open OfferState (empty)
open OfferBook (run step)
open SHAMap (Tree)

variable {b u : Table} {t : Tree}
set_option maxRecDepth 8192

theorem early (sep : OfferDemo.Separate) (done : OfferProof.Completed scope (OfferTrace.first t) b) :
    Pattern b ∧ ∀ r, Live (data (OfferTrace.first t) b) r ↔ r = primary ∨ r = secondary := by
  have same : run empty (OfferTrace.first t) = OfferDemo.book := OfferDemo.issued
  have spec (r q : Nat) :
      number slot ∈ project b (.book r q) ↔ (r = primary ∨ r = secondary) ∧ q = 0 := by
    rw [(OfferProof.facts done).2.2.2,same,(OfferDemo.full sep).2]
    simp only [reduceCtorEq,OfferCancel.Ref.book.injEq,false_or,or_and_right]
  have h : Pattern b := fun r q => (spec r q).mp
  exact ⟨h,fun r => (BookTrial.live done h r).trans ((spec r 0).trans (and_iff_left rfl))⟩

theorem late (sep : OfferDemo.Separate) (done : OfferProof.Completed scope (both t) u) :
    Pattern u ∧ ∀ r, ¬ Live (data (both t) u) r := by
  have endRun : run empty (both t) = step OfferDemo.book (.cancel (OfferDemo.revoke t)) := by
    simp only [run,both,OfferTrace.first,List.foldl_append,List.foldl_cons,List.foldl_nil,OfferDemo.issued]
  have cleared (r q : Nat) : number slot ∉ project u (.book r q) := by
    rw [(OfferProof.facts done).2.2.2,endRun]
    exact (OfferDemo.later sep).2 _
  have h : Pattern u := fun r q hit => (cleared r q hit).elim
  exact ⟨h,fun r live => cleared r 0 ((BookTrial.live done h r).mp live)⟩

theorem level {r : Nat} {member : Bool} (inside : Between (start member) r)
    (which : r = primary ∨ r = secondary)
    (excluded : ¬ Between (start member) (root (!member))) : r = root member := by
  cases member <;> rcases which with rfl|rfl
  · exact (excluded inside).elim
  · rfl
  · rfl
  exact (excluded inside).elim

theorem search (test : checked = true) (done : OfferProof.Completed scope (OfferTrace.first t) b)
    (member : Bool) :
    let v := data (OfferTrace.first t) b
    (BookTip.step (start member) (view v 0)).found = true ∧
    BookChoice.Chosen v (start member) 0 (root member) 0 slot value := by
  obtain ⟨distinct,clean,inside,excluded⟩ := BookBounds.range test member
  have sep := (DirectoryMember.apart distinct).1
  obtain ⟨pat,desc⟩ := early sep done
  have ok := BookTrial.valid distinct done OfferTrace.widths.1
  have valid := BookTrial.range done pat clean
  have live : Live (data (OfferTrace.first t) b) (root member) :=
    (desc _).mpr (by cases member; exact .inr rfl; exact .inl rfl)
  have hit := (BookRange.exists_iff ok valid).mpr ⟨_,inside,live⟩
  obtain ⟨r,q,k,o,choice⟩ := BookChoice.best ok valid hit
  have key : k = slot := choice.member
  subst k
  have where' : number slot ∈ project b (.book r q) :=
    List.mem_of_mem_head? (show number slot ∈ ((b (.book r)).indexes q).head? from choice.position)
  obtain ⟨which,rfl⟩ := pat _ _ where'
  have key := level (BookRange.candidate ok valid choice.located.1.1).1 which excluded
  subst r
  have same : run empty (OfferTrace.first t) = OfferDemo.book := OfferDemo.issued
  have old : (run empty (OfferTrace.first t)).orders slot = some o := choice.present
  rw [same,(OfferDemo.full sep).1] at old
  obtain rfl := Option.some.inj old
  exact ⟨hit,choice⟩

theorem withdrawn (test : checked = true) (done : OfferProof.Completed scope (both t) u)
    (member : Bool) :
    (BookTip.step (start member) (view (data (both t) u) 0)).found = false := by
  obtain ⟨distinct,clean,_⟩ := BookBounds.range test member
  obtain ⟨pat,none⟩ := late (DirectoryMember.apart distinct).1 done
  have ok := BookTrial.valid distinct done OfferTrace.widths.2
  have valid := BookTrial.range done pat clean
  rw [Bool.eq_false_iff]
  intro hit
  obtain ⟨r,_,present⟩ := (BookRange.exists_iff ok valid).mp hit
  exact none r present

end XRPL.BookDemo
