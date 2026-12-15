import CrossingReplay

/-! Selection inside OfferCreate::doApply before transaction processing
    decides whether to reset the view or keep any changes. -/
namespace XRPL.CrossingSelect
open CrossingErase (finish)
open CrossingFrame (chain)
open CrossingReplay
open OfferState (State Scope Sound)
open OfferCancel (Key)
open OfferCall (Create cancelFirst decision)
open OfferEdit (Edit)
open DirectoryBook (Table)
open OfferChain (Matches)
open Crossing (Math Facts Plan Reply)
open OfferDecision (Result kill)

def choose {α : Type} (d : Result) (a b : α) := if d.primary then a else b
def state (s : State) (e : Create) (m : Math) (f : Facts) (xs : List Edit) (ks : List Key) :=
  choose (decision s (withFlow e m f xs ks)) (finish (main s e xs) ks) (finish s ks)
def table (s : State) (b : Table) (e : Create) (m : Math) (f : Facts)
    (xs : List Edit) (ks : List Key) :=
  choose (decision s (withFlow e m f xs ks))
    (chain (main s e xs) (pages s b e xs) ks) (chain s b ks)

variable {s : State} {D : Scope} {ks : List Key} {k : Key} {b : Table}
  {m : Math} {f : Facts} {p : Plan} {z : Reply} {e : Create} {xs : List Edit}

theorem active (ok : Sound D s) (link : Matches s b) (valid : Valid D s e xs ks)
    (called : Replied s e m f xs ks p z) :
    Sound D (state s e m f xs ks) ∧
    Matches (state s e m f xs ks) (table s b e m f xs ks) ∧
    ∀ k ∈ ks, (state s e m f xs ks).orders k = none := by
  obtain ⟨a,c,_⟩ := sandbox ok link valid called
  unfold state table choose
  split
  · exact ⟨a.1,a.2.2.1,fun i h => (a.2.2.2.1 i).trans (if_pos h)⟩
  exact ⟨c.1,c.2.2.1,fun i h => (c.2.2.2.1 i).trans (if_pos h)⟩

theorem killed (rc : decision s (withFlow e m f xs ks) = kill) :
    state s e m f xs ks = finish s ks ∧ table s b e m f xs ks = chain s b ks ∧
    ∀ k ∉ ks, (state s e m f xs ks).orders k = s.orders k := by
  rw [state,table,rc]
  exact ⟨rfl,rfl,fun i h => (CrossingErase.last s ks i).trans (if_neg h)⟩

theorem failed_limited (ok : Sound D s) (link : Matches s b) (valid : Valid D s e xs ks)
    (called : Replied s e m f xs ks p z)
    (before : CrossingDecision.Before e.ctx.r e.x e.app e.facts.close (cancelFirst s e).1)
    (failed : z.code ≠ 0)
    (positive : (packet e).pays.positive = true ∧ (packet e).gets.positive = true)
    (limited : OfferCreate.flag e.x 0x40000 = true ∨ OfferCreate.flag e.x 0x20000 = true) :
    decision s (withFlow e m f xs ks) = kill ∧
      ∀ i, D.keys i → ∀ a, OfferIndex.number i ∈ DirectoryBook.project (table s b e m f xs ks) a ↔
        i ∉ ks ∧ OfferIndex.number i ∈ DirectoryBook.project b a := by
  have normal : CrossingCleanup.Normal z.removable := by
    rw [called.observations]; exact CrossingErase.normal _ _ _
  have h : decision s (withFlow e m f xs ks) = kill :=
    CrossingDecision.failed_path_limited before called.started called.response normal
      failed positive limited
  rw [(killed (b := b) h).2.1]
  exact ⟨h,(sandbox ok link valid called).2.1.2.2.2.2⟩

theorem restored (rc : decision s (withFlow e m f xs ks) = kill)
    (target : OfferCall.replacement e = some k) (other : k ∉ ks) :
    (cancelFirst s e).2.orders k = none ∧ (state s e m f xs ks).orders k = s.orders k := by
  refine ⟨?_,(killed (b := DirectoryBook.emptyTable) rc).2.2 _ other⟩
  rw [cancelFirst,target]
  exact OfferEdit.cleared ..

end XRPL.CrossingSelect
