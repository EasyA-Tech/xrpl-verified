import FlowInterfaceCrossing
import FlowAccounting

/-! Resolve the engine's returned identifiers only after its view decision.
    Each surviving removal is looked up in both offer sandboxes. -/
namespace XRPL.FlowInterfaceErase
open FlowInterface FlowInterfaceCrossing
open FlowInterfaceIntegral (World exit current normalized)
open OfferIndex (number)
open OfferState (State Sound Scope)
open OfferChain (Matches)
open Crossing (Plan Facts Math)
open Activation (Rules)

def Resolved (a : Access) (z : Output) :=
  ∀ i ∈ z.removable, number (a.key i) = i

def Covered (D : Scope) (a : Access) (z : Output) :=
  Resolved a z ∧ ∀ i ∈ z.removable, D.keys (a.key i)

variable {r : Rules} {x : OfferCreate.Packet} {m : Math} {f : Facts}
  {w : World} {base : Nat} {a : Access} {p : Plan} {z : Output}
  {D : Scope} {b c : DirectoryBook.Table} {k : OfferCancel.Key}

theorem inverse {α β : Type} (f : α → β) (g : β → α) (xs : List α)
    (h : ∀ i ∈ xs, g (f i) = i) : (xs.map f).map g = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨eq,tail⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.map_cons,eq,ih tail]

theorem decoded (h : Resolved a z) : (keys a z).map number = z.removable :=
  inverse a.key number z.removable h

theorem cover (h : Covered D a z) : CrossingErase.Covered D (keys a z) := by
  intro k mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact h.2 i hi

theorem index (h : Covered D a z) (inside : D.keys k) :
    k ∈ keys a z ↔ number k ∈ z.removable := by
  constructor
  · intro mem
    rw [← decoded h.1];exact List.mem_map_of_mem mem
  · intro mem
    have eq := D.apart _ _ (h.2 _ mem) inside (h.1 _ mem)
    exact List.mem_map.mpr ⟨_,mem,eq⟩

theorem targets (ok : Crossing.plan r x m f = .ok p)
    (h : Resolved a (send r w base p)) :
    (flowCross r x m f w base a).targets = (send r w base p).removable := by
  rw [executed ok,CrossingCleanup.targets (started ok) (z:=reply a (send r w base p)) rfl]
  exact (CrossingErase.targets ..).trans (decoded h)

theorem restored (ok : Crossing.plan r x m f = .ok p)
    (bad : (send r w base p).code ≠ 0)
    (h : Covered D a (send r w base p))
    (main : Sound D (a.primary base)) (other : Sound D a.cancel)
    (primary : Matches (a.primary base) b) (cancel : Matches a.cancel c) :
    let z := send r w base p
    let y := flowCross r x m f w base a
    y.cross = Crossing.unchanged x 0 ∧ y.targets = z.removable ∧
    CrossingFrame.Applied D (a.primary base) b (keys a z) ∧
    CrossingFrame.Applied D a.cancel c (keys a z) ∧
    ∀ side, (Crossing.drops y side).Nodup ∧
      ∀ k, D.keys k → (number k ∈ Crossing.drops y side ↔
        number k ∈ z.removable ∧
          ((CrossingFrame.Side side (a.primary base) a.cancel).orders k).isSome = true) := by
  obtain ⟨same,view⟩ := failed (a:=a) ok bad
  refine ⟨same,targets ok h.1,?_⟩
  have seen : (reply a (send r w base p)).removable =
      CrossingErase.observe (a.primary base) a.cancel (keys a (send r w base p)) := by
    unfold reply;rw [view]
  obtain ⟨one,two,_,both⟩ := CrossingFrame.both main other (cover h) primary cancel
    (started (a:=a) (base:=base) (w:=w) ok) rfl seen
  refine ⟨one,two,?_⟩
  rw [executed ok]
  exact fun side => ⟨(both side).1,fun k inside =>
    ((both side).2 k inside).trans (and_congr_left (fun _ => index h inside))⟩

theorem failure_keys (ok : Crossing.plan r x m f = .ok p)
    (bad : (send r w base p).code ≠ 0)
    (h : Resolved a (send r w base p)) (valid : normalized (packet p.request) = true)
    (ready : (w.build (query base (packet p.request))).code = 0) :
    let y := flowCross r x m f w base a
    let j := current w base (packet p.request)
    y.targets = (exit r w j).state.ledger.permanent ∧ y.targets.Pairwise (· < ·) ∧
      ∀ side, (Crossing.drops y side).Nodup := by
  have eq := (targets ok h).trans ((FlowInterfaceIntegral.rollback valid ready bad).2.1)
  have order : (flowCross r x m f w base a).targets.Pairwise (· < ·) := by
    rw [eq];exact (FlowAccounting.accounts ..).clean
  refine ⟨eq,order,?_⟩
  intro side
  exact CrossingCleanup.unique side (order.imp (fun less => Nat.ne_of_lt less))

theorem construction_error (ok : Crossing.plan r x m f = .ok p)
    (bad : (w.build (query base (packet p.request))).code ≠ 0) :
    let y := flowCross r x m f w base a
    y.cross = Crossing.unchanged x 0 ∧ y.targets = [] ∧ y.attempts = [] := by
  have h : send r w base p =
      FlowInterface.failed base (w.build (query base (packet p.request))).code :=
    FlowInterfaceRoute.rejected bad
  have err : (send r w base p).code ≠ 0 := by rw [h];exact bad
  refine ⟨(FlowInterfaceCrossing.failed ok err).1,?_⟩
  rw [executed ok,Crossing.run,started ok,h]
  exact ⟨rfl,rfl⟩

end XRPL.FlowInterfaceErase
