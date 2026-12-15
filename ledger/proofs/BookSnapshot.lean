import MapSupport
import BookTipPage
import BookTipRange

/-! Materialize a BookTip view using a single tree for successor
    enumeration, page reads and offer reads. -/
namespace XRPL.BookSnapshot
open DirectoryOverlay (Slot Stamp address recover Covered)
open DirectoryChain (Dir)
open OfferState (Scope empty Order)
open SHAMap (Tree)
open BookTip (Cursor View candidates)
open DirectoryLinks (entries)
open OfferIndex (number)

structure Data where
  scope : Scope
  keys : List OfferCancel.Key
  events : List OfferBook.Event
  stamps : OfferStore.Stamp
  slots : List Slot
  meta : Stamp
  table : DirectoryBook.Table

noncomputable def tree (v : Data) :=
  DirectoryProof.build v.keys v.stamps v.events v.slots v.meta v.table
def book (v : Data) (r : Nat) := v.table (.book r)
noncomputable def orders (v : Data) := OfferBook.run empty v.events

noncomputable def peek (t : Tree) (i : Nat) : Option Order := do
  let bytes ← MapKeys.read t i
  let o ← OfferRecord.decode (bytes.map Fin.val)
  return o.order

noncomputable def fromTree (t : Tree) (fuel : Nat) : View :=
  ⟨MapWalk.keys t,fun r => BookTipPage.first r (recover t (.book r)) fuel,
    fun i => (peek t i).isSome⟩

noncomputable def view (v : Data) (fuel : Nat) := fromTree (tree v) fuel

structure Valid (v : Data) : Prop where
  done : OfferProof.Completed v.scope v.events v.table
  cover : OfferStore.Covers v.scope v.keys
  fit : OfferStore.Width v.stamps v.events
  apart : DirectoryProof.Apart v.scope v.slots
  sep : DirectoryOverlay.Distinct v.slots
  width : DirectoryOverlay.Sized v.slots v.meta

def Between (s : Cursor) (r : Nat) := s.book < r ∧ r < s.limit
def Live (v : Data) (r : Nat) := entries (book v r) ≠ []
def Root (v : Data) (r : Nat) := (Dir.book r,0) ∈ v.slots

structure Range (v : Data) (s : Cursor) (fuel : Nat) : Prop where
  offers : ∀ k ∈ v.keys, ¬ Between s (number k)
  pages : ∀ q ∈ v.slots, Between s (DirectoryAddress.number q.1 q.2) →
    q = (Dir.book (DirectoryAddress.number q.1 q.2),0)
  complete : ∀ r, Between s r → Live v r → Root v r
  cover : ∀ r, Between s r → Root v r → Covered v.slots v.table (.book r)
  budget : ∀ r, Between s r → Root v r → (book v r).pages.length ≤ fuel

variable {v : Data} {s : Cursor} {r i fuel : Nat} {k : OfferCancel.Key} {o : Order}

theorem valid (ok : Valid v) : Mutation.canonical (tree v) :=
  DirectoryOverlay.canonical (OfferStore.completed ok.done ok.cover ok.fit).1

theorem sorted (ok : Valid v) : BookTip.Sorted (view v fuel) := MapWalk.sorted (valid ok)

theorem succ (v : Data) (s : Cursor) (fuel : Nat) :
    BookTipWalk.succ s (view v fuel) = MapKeys.successor (tree v) s.book s.limit := by
  change ((MapWalk.keys (tree v)).filter (BookTip.eligible s)).head? =
    (MapWalk.keys (tree v)).find? (BookTip.eligible s)
  rw [List.head?_filter]

theorem page (ok : Valid v) (mem : (Dir.book r,i) ∈ v.slots) :
    recover (tree v) (.book r) i = DirectoryChain.read (book v r) i :=
  DirectoryOverlay.agreement ok.done (OfferStore.completed ok.done ok.cover ok.fit).1
    ok.sep ok.width mem

theorem order (ok : Valid v) (mem : v.scope.keys k) (hit : (orders v).orders k = some o) :
    OfferStore.recover (tree v) k = some o ∧ peek (tree v) (number k) = some o := by
  have found : OfferStore.recover (tree v) k = some o :=
    (DirectoryProof.order (m := v.meta) ok.done ok.cover ok.fit ok.apart mem).trans hit
  refine ⟨found,?_⟩
  rw [OfferStore.recover,SHAMap.complete] at found
  simp only [peek,MapKeys.read,SHAMap.complete,OfferIndex.number,
    show DirectoryBookCheck.key (CredDomainKeys.unsigned (OfferIndex.digest k)) =
      OfferIndex.digest k from CredStore.from_digest _,Option.bind_eq_bind]
  obtain ⟨bytes,read,decoded⟩ := Option.bind_eq_some.mp found
  rw [read,Option.some_bind]
  unfold OfferStore.decode at decoded
  obtain ⟨value,row,eq⟩ := Option.bind_eq_some.mp decoded
  rw [row,Option.some_bind]
  split at eq
  · exact eq
  contradiction

end XRPL.BookSnapshot
