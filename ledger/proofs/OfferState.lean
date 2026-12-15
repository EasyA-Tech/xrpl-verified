import OfferPages
import OfferIndex
import OfferCreate

/-! A scoped map of offers and projected page contents, allowing additional
    indexes outside the chosen key set. -/
namespace XRPL.OfferState
open OfferCancel (Key Row Ref refs)
open OfferIndex (number)
open OfferPages (Pages)

structure Order where
  row : Row
  pays : OfferCreate.Amount
  gets : OfferCreate.Amount
  quality : Nat
  expiration : Option Nat
  passive : Bool
  sell : Bool
  deriving DecidableEq, Repr

structure State where
  orders : Key → Option Order
  pages : Pages

def empty : State := ⟨fun _ => none,OfferPages.empty⟩

structure Scope where
  keys : Key → Prop
  sized : ∀ k, keys k → OfferIndex.Sized k
  apart : ∀ k j, keys k → keys j → number k = number j → k = j

def Valid (k : Key) (o : Order) :=
  (o.row.account,o.row.sequence) = k ∧ o.row.index = number k ∧
  OfferCancel.Hybrid o.row ∧ (refs o.row).Nodup ∧
  o.pays.positive = true ∧ o.gets.positive = true

def Linked (s : State) (k : Key) :=
  ∀ p, number k ∈ s.pages p ↔ ∃ o, s.orders k = some o ∧ p ∈ refs o.row

def Sound (D : Scope) (s : State) :=
  OfferPages.Sound s.pages ∧ ∀ k, D.keys k →
    (∀ o, s.orders k = some o → Valid k o) ∧ Linked s k

def place (s : State) (k : Key) (o : Order) : State :=
  ⟨fun j => if j = k then some o else s.orders j,
    OfferPages.insert s.pages (number k) (refs o.row)⟩

def erase (s : State) (k : Key) (o : Order) : State :=
  ⟨fun j => if j = k then none else s.orders j,
    OfferPages.delete s.pages (number k) (refs o.row)⟩

variable {s : State} {k j : Key} {D : Scope} {o : Order} {p : Ref}

theorem initial (D : Scope) : Sound D empty := by
  refine ⟨OfferPages.initial,?_⟩
  simp [empty,Linked,OfferPages.empty]

theorem contents (ok : Sound D s) (mem : D.keys k) (found : s.orders k = some o) :
    number k ∈ s.pages p ↔ p ∈ refs o.row := by
  rw [(ok.2 k mem).2 p,found]
  simp

theorem vacant (ok : Sound D s) (mem : D.keys k) (fresh : s.orders k = none) :
    number k ∉ s.pages p := by simp [(ok.2 k mem).2 p,fresh]

theorem ready (ok : Sound D s) (mem : D.keys k) (fresh : s.orders k = none)
    (valid : Valid k o) (room : ∀ q ∈ refs o.row, (s.pages q).length < 32) :
    OfferPages.Ready s.pages (number k) (refs o.row) :=
  ⟨valid.2.2.2.1,fun q h => ⟨vacant ok mem fresh,room q h⟩⟩

theorem placed (ok : Sound D s) (mem : D.keys k) (fresh : s.orders k = none)
    (valid : Valid k o) (room : ∀ q ∈ refs o.row, (s.pages q).length < 32) :
    Sound D (place s k o) := by
  refine ⟨OfferPages.insertion ok.1 (ready ok mem fresh valid room),?_⟩
  intro j inScope
  by_cases same : j = k
  · subst j
    refine ⟨?_,fun q => ?_⟩
    · intro v h
      simp [place] at h
      exact h ▸ valid
    · have clear : number k ∉ s.pages q := vacant ok mem fresh
      simp [place,OfferPages.added,clear]
  have diff : number j ≠ number k := fun h => same (D.apart _ _ inScope mem h)
  refine ⟨?_,fun q => ?_⟩
  · simpa only [place,if_neg same] using (ok.2 _ inScope).1
  simpa [place,same,diff,OfferPages.added] using (ok.2 j inScope).2 q

theorem present (ok : Sound D s) (mem : D.keys k) (found : s.orders k = some o) :
    OfferPages.Present s.pages o.row.index (refs o.row) := by
  have v := (ok.2 k mem).1 o found
  rw [v.2.1]
  exact ⟨v.2.2.2.1,fun _ h => (contents ok mem found).mpr h⟩

theorem erased (ok : Sound D s) (mem : D.keys k) (found : s.orders k = some o) :
    Sound D (erase s k o) := by
  refine ⟨OfferPages.deletion ok.1 _ _,?_⟩
  intro j inScope
  by_cases same : j = k
  · subst j
    refine ⟨by simp [erase],fun q => ?_⟩
    simp [erase,OfferPages.erased ok.1,contents ok mem found]
  have diff : number j ≠ number k := fun h => same (D.apart _ _ inScope mem h)
  refine ⟨?_,fun q => ?_⟩
  · simpa only [erase,if_neg same] using (ok.2 _ inScope).1
  simpa [erase,same,diff,OfferPages.erased ok.1] using (ok.2 j inScope).2 q

theorem calls (ok : Sound D s) (mem : D.keys k) (found : s.orders k = some o) :
    OfferDetach.result OfferPages.remove s.pages o.row = ⟨0,none,refs o.row,-1⟩ ∧
    (OfferDetach.trial OfferPages.remove s.pages o.row).staged = (erase s k o).pages := by
  have done := OfferDetach.result_success (OfferPages.erase_run (present ok mem found))
  rw [(ok.2 k mem).1 o found |>.2.1] at done
  exact done

theorem book_restore (ok : Sound D s) (mem : D.keys k) (fresh : s.orders k = none)
    (valid : Valid k o) (room : ∀ q ∈ refs o.row, (s.pages q).length < 32) (d i : Nat) :
    (erase (place s k o) k o).pages (.book d i) = s.pages (.book d i) :=
  OfferPages.book_inverse (ready ok mem fresh valid room)

theorem absent (ok : Sound D s) (mem : D.keys k) (found : s.orders k = some o) (q : Ref) :
    number k ∉ (erase s k o).pages q :=
  vacant (erased ok mem found) mem (by simp [erase])


end XRPL.OfferState
