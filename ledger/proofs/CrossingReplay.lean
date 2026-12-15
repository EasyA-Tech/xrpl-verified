import CrossingFrame

/-! Compose explicit replacement, path edits, stale removals and
    the decision to place an order. Path edits are checked inputs. -/
namespace XRPL.CrossingReplay
open CrossingErase
open CrossingFrame (Applied chain Side)
open OfferState (State Scope Sound)
open OfferCancel (Key)
open OfferCall (Create cancelFirst replacement decision crossing)
open OfferEdit (Ready Edit)
open DirectoryBook (Table)
open OfferChain (Matches)
open Crossing (Math Facts Reply Plan run drops input plan)

def main (s : State) (e : Create) (xs : List Edit) :=
  OfferEdit.run (cancelFirst s e).2 xs
def pages (s : State) (b : Table) (e : Create) (xs : List Edit) :=
  OfferChain.flow (cancelFirst s e).2 (OfferChain.prior s b e) xs

def packet (e : Create) := input e.ctx.r e.x e.app
def request (e : Create) (m : Math) (f : Facts) := run e.ctx.r (packet e) m f
def withFlow (e : Create) (m : Math) (f : Facts) (xs : List Edit) (ks : List Key) :=
  {e with app := Crossing.bind e.ctx.r e.x m f e.app,edits := xs ++ edits ks}

structure Valid (D : Scope) (s : State) (e : Create) (xs : List Edit) (ks : List Key) : Prop where
  first : ∀ k, replacement e = some k → D.keys k
  path : Ready D (cancelFirst s e).2 xs
  stale : Covered D ks

structure Replied (s : State) (e : Create) (m : Math) (f : Facts)
    (xs : List Edit) (ks : List Key) (p : Plan) (z : Reply) : Prop where
  started : plan e.ctx.r (packet e) m f = .ok p
  response : f.response = some z
  observations : z.removable = observe (main s e xs) s ks

variable {s : State} {D : Scope} {ks : List Key} {k : Key} {b : Table}
  {m : Math} {f : Facts} {p : Plan} {z : Reply} {e : Create} {xs ys : List Edit}

theorem join (a : Ready D s xs) (c : Ready D (OfferEdit.run s xs) ys) :
    Ready D s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact c
  | cons x xs ih => exact ⟨a.1,ih a.2 c⟩

theorem prior (ok : Sound D s) (link : Matches s b) (valid : Valid D s e xs ks) :
    (cancelFirst s e).1 = 0 ∧ Sound D (main s e xs) ∧ Matches (main s e xs) (pages s b e xs) := by
  obtain ⟨rc,mid,_⟩ := OfferCall.first_ok ok valid.first
  exact ⟨rc,(OfferEdit.history mid valid.path).1,
    OfferChain.edits_match mid (OfferChain.previous ok link valid.first) valid.path⟩

theorem same (s : State) (e : Create) (m : Math) (f : Facts) (xs : List Edit) (ks : List Key) :
    cancelFirst s (withFlow e m f xs ks) = cancelFirst s e := rfl

theorem scope (valid : Valid D s e xs ks) :
    OfferBook.Scoped D s (.create (withFlow e m f xs ks)) :=
  ⟨valid.first,fun _ _ => join valid.path (ready valid.stale)⟩

theorem call (active : (OfferDecision.initial e.ctx.r e.x e.app).stopped = false) :
    crossing s (withFlow e m f xs ks) = finish (main s e xs) ks := by
  rw [crossing,same]
  change (if (OfferDecision.initial e.ctx.r e.x e.app).stopped then _ else
    OfferEdit.run (cancelFirst s e).2 (xs ++ edits ks)) = _
  simp only [active,Bool.false_eq_true,if_false,OfferEdit.run,List.foldl_append]
  rfl

theorem sandbox (ok : Sound D s) (link : Matches s b) (valid : Valid D s e xs ks)
    (response : Replied s e m f xs ks p z) :
    Applied D (main s e xs) (pages s b e xs) ks ∧ Applied D s b ks ∧
    (request e m f).targets = ks.map OfferIndex.number ∧
    ∀ flag, (drops (request e m f) flag).Nodup ∧
      ∀ k, D.keys k → (OfferIndex.number k ∈ drops (request e m f) flag ↔
        k ∈ ks ∧ ((Side flag (main s e xs) s).orders k).isSome = true) := by
  obtain ⟨_,sound,match'⟩ := prior ok link valid
  exact CrossingFrame.both sound ok valid.stale match' link response.started response.response
    response.observations

theorem saved (active : (OfferDecision.initial e.ctx.r e.x e.app).stopped = false)
    (ret : OfferBook.kept e.ctx (OfferCall.code s (withFlow e m f xs ks)) = true) :
    OfferBook.base s (.create (withFlow e m f xs ks)) = finish (main s e xs) ks := by
  change OfferBook.kept (withFlow e m f xs ks).ctx _ = true at ret
  rw [OfferBook.base,if_pos ret,call active]

theorem placed (hit : OfferBook.put s (.create (withFlow e m f xs ks)) =
    some (withFlow e m f xs ks)) :
    OfferBook.step s (.create (withFlow e m f xs ks)) =
      OfferState.place (finish (main s e xs) ks) (OfferCall.index e)
        (OfferCall.order (withFlow e m f xs ks)) ∧
    ∃ p, (request e m f).request = some p ∧ p.partialPayment = true ∧ p.domain = e.x.domain := by
  have placed' : (decision s (withFlow e m f xs ks)).place = true :=
    OfferDecision.place_iff.mpr (OfferBook.created_iff.mp hit).2.2.2.2
  have active : (OfferDecision.initial e.ctx.r e.x e.app).stopped = false := (OfferBook.created_iff.mp hit).2.2.2.2.2.2.1
  have ret : OfferBook.kept e.ctx (OfferCall.code s (withFlow e m f xs ks)) = true := by
    rw [OfferBook.put] at hit
    split at hit
    · next h => exact (Bool.and_eq_true _ _).mp h |>.1
    contradiction
  obtain ⟨q,_,_,_,_,req,part,dom⟩ := CrossingDecision.every_placement (r := e.ctx.r)
    (x := e.x) (m := m) (f := f) (app := e.app) (close := e.facts.close)
    (cancel := (cancelFirst s e).1) placed'
  refine ⟨?_,q.request,req,part,dom⟩
  rw [OfferBook.step,hit,saved active ret]
  rfl

end XRPL.CrossingReplay
