import BookRange

/-! The selected index belongs to a recovered offer, at the head of
    the lowest nonempty directory strictly inside the book interval. -/
namespace XRPL.BookChoice
open BookSnapshot BookRange
open BookTip (Cursor candidates step)
open BookTipBest (Located)
open DirectoryLinks (entries)
open OfferCancel (Key)
open OfferState (Order)
open OfferIndex (number)
open OfferBook (Event)
open DirectoryBook (project)

structure Chosen (v : Data) (s : Cursor) (fuel r q : Nat) (k : Key) (o : Order) : Prop where
  head : (entries (book v r)).head? = some (number k)
  position : ((book v r).indexes q).head? = some (number k)
  placed : OfferCancel.Ref.book r q ∈ OfferCancel.refs o.row
  member : v.scope.keys k
  present : (orders v).orders k = some o
  exact : OfferStore.recover (tree v) k = some o
  decoded : peek (tree v) (number k) = some o
  located : Located s (view v fuel) r (OfferIndex.page r q) (number k)
  minimal : ∀ j, Between s j → Live v j → r ≤ j
  explained : ∃ e, OfferProof.Explained v.events k o e

variable {v : Data} {s : Cursor} {fuel r d i q : Nat} {k : Key} {o : Order}

theorem chosen (ok : Valid v) (h : Range v s fuel) (pos : Located s (view v fuel) r d i) :
    ∃ q k o, d = OfferIndex.page r q ∧ i = number k ∧ Chosen v s fuel r q k o := by
  obtain ⟨valid,reads,enough⟩ := agrees ok h pos.1.1
  obtain ⟨head,q,rfl,localHead⟩ := BookTipPage.seen valid reads enough
    (root := r) (d := d) (i := i) pos.1.2.1
  have inside : i ∈ project v.table ((DirectoryChain.Dir.book r).ref q) :=
    List.mem_of_mem_head? (show i ∈ ((book v r).indexes q).head? from localHead)
  obtain ⟨k,o,mem,rfl,live,ref⟩ := DirectoryRange.owner ok.done inside
  obtain ⟨saved,row⟩ := order ok mem live
  refine ⟨q,k,o,rfl,rfl,head,localHead,ref,mem,live,saved,row,pos,?_,OfferProof.origin ok.done live⟩
  intro j within nonempty'
  have candidate := included ok h within nonempty'
  exact pos.1.2.2 j candidate ((nonempty ok h candidate).mpr nonempty')

theorem best (ok : Valid v) (h : Range v s fuel) (hit : (step s (view v fuel)).found = true) :
    ∃ r q k o, Chosen v s fuel r q k o := by
  obtain ⟨r,d,i,pos⟩ := BookTipBest.best (sorted ok) hit
  obtain ⟨q,k,o,_,_,choice⟩ := chosen ok h pos
  exact ⟨r,q,k,o,choice⟩

theorem cursor (got : Chosen v s fuel r q k o) :
    let t := (step s (view v fuel)).tip
    t.valid = true ∧ t.book+1 = r ∧ t.limit = s.limit ∧ t.dir = OfferIndex.page r q ∧
    t.index = number k ∧ t.entry = true ∧ t.quality = r % 2^64 := by
  obtain ⟨_,_,a,b,c,d,e,f,g⟩ := BookTipBest.selected got.located
  refine ⟨a,b,c,d,e,?_,g⟩
  rw [f]
  change (peek (tree v) (number k)).isSome = true
  rw [got.decoded]; rfl

theorem quality {base : Nat} (one : BookTipRange.Single base s) (got : Chosen v s fuel r q k o) :
    0 < r % 2^64 ∧ ∀ j, Between s j → Live v j → r % 2^64 ≤ j % 2^64 := by
  obtain ⟨_,pos,eq⟩ := BookTipRange.within one got.located.1.1
  refine ⟨pos,?_⟩
  intro j h live
  have min := got.minimal j h live
  obtain ⟨align,lo,lim⟩ := one
  obtain ⟨x,y⟩ := h
  omega

end XRPL.BookChoice
