import FlowInterfaceIntegral
import CrossingSelect

/-! The crossing request is built from the already tick-adjusted packet.
    The response is computed by the flow interface and a signed balance lookup. -/
namespace XRPL.FlowInterfaceCrossing
open FlowInterface
open FlowInterfaceIntegral (World flow config maximum)
open Activation (Rules)
open OfferCreate (Amount flag)
open Crossing (Math Facts Plan)

def via : Element := ⟨none,some (.currency 0),none⟩

def packet (q : Crossing.Request) : Packet :=
  ⟨q.deliver,q.source,q.destination,if q.viaXRP then [[via]] else [],q.defaultPath,
   q.partialPayment,q.ownerPays,if q.sell then .sell else .buy,
   some q.threshold,some q.sendMax,q.domain⟩

structure Access where
  primary : Nat → OfferState.State
  cancel : OfferState.State
  key : Nat → OfferCancel.Key
  balance : Nat → Option Amount

def keys (a : Access) (z : Output) := z.removable.map a.key

def reply (a : Access) (z : Output) : Crossing.Reply :=
  ⟨z.code,z.actualIn,z.actualOut,CrossingErase.observe (a.primary z.view) a.cancel (keys a z)⟩

def answered (f : Facts) (a : Access) (z : Output) : Facts :=
  {f with response := some (reply a z),finish := a.balance z.view}

def send (r : Rules) (w : World) (base : Nat) (p : Plan) :=
  flow r w base (packet p.request)

def connected (r : Rules) (x : OfferCreate.Packet) (m : Math) (f : Facts)
    (w : World) (base : Nat) (a : Access) : Facts :=
  match Crossing.plan r x m f with
  | .error _ => f
  | .ok p => answered f a (send r w base p)

def flowCross (r : Rules) (x : OfferCreate.Packet) (m : Math) (f : Facts)
    (w : World) (base : Nat) (a : Access) :=
  Crossing.run r x m (connected r x m f w base a)

variable {r : Rules} {x : OfferCreate.Packet} {m : Math} {f : Facts}
  {w : World} {base : Nat} {a : Access} {p : Plan} {z : Output}

theorem terms (r : Rules) (q : Crossing.Request) :
    let x := packet q
    let t := (config r x).terms
    input x = q.sendMax.asset ∧ x.deliver = q.deliver ∧
    t.partialPayment = q.partialPayment ∧ t.limit = some q.threshold ∧
    t.mode = (if q.sell then .sell else .buy) ∧
    t.target = q.deliver.mantissa ∧ t.maximum = maximum x :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem route (ok : Crossing.plan r x m f = .ok p) (base : Nat) :
    let y := packet p.request
    let q := query base y
    q.source = x.account ∧ q.destination = x.account ∧
    q.ammSource = x.account ∧ q.multi = false ∧
    q.sendMax = some p.request.sendMax.asset ∧ q.domain = x.domain ∧
    q.defaultPath = true ∧ q.ownerPays = true ∧
    q.threshold = some p.request.threshold ∧
    q.paths = (if !x.gets.asset.native && !x.pays.asset.native then [[via]] else []) ∧
    y.partialPayment = !(flag x 0x40000) ∧
    q.mode = (if flag x 0x80000 then .sell else .buy) := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := CrossingPrice.launch_iff.mp ok
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem same_plan : Crossing.plan r x m (connected r x m f w base a) = Crossing.plan r x m f := by
  rw [connected]
  split <;> rfl

theorem rejected {c : Int} (bad : Crossing.plan r x m f = .error c) :
    flowCross r x m f w base a = ⟨Crossing.unchanged x c,none,[],[]⟩ := by
  rw [flowCross,Crossing.run,same_plan,bad]

theorem connected_eq (ok : Crossing.plan r x m f = .ok p) :
    connected r x m f w base a = answered f a (send r w base p) := by
  simp [connected,ok]

theorem started (ok : Crossing.plan r x m f = .ok p) :
    Crossing.plan r x m (answered f a (send r w base p)) = .ok p := ok

theorem executed (ok : Crossing.plan r x m f = .ok p) :
    flowCross r x m f w base a = Crossing.run r x m (answered f a (send r w base p)) := by
  rw [flowCross,connected_eq ok]

theorem launched (ok : Crossing.plan r x m f = .ok p) :
    (flowCross r x m f w base a).request = some p.request :=
  CrossingRequest.launch (same_plan.trans ok)

theorem normal (a : Access) (z : Output) : CrossingCleanup.Normal (reply a z).removable :=
  CrossingErase.normal _ _ _

theorem response (ok : Crossing.plan r x m f = .ok p) :
    let z := send r w base p
    (flowCross r x m f w base a).cross =
      Crossing.residual x m (answered f a z) p (reply a z) := by
  rw [executed ok]
  exact CrossingResidual.cleanup (started ok) rfl (normal a _)

theorem failed (ok : Crossing.plan r x m f = .ok p) (bad : (send r w base p).code ≠ 0) :
    (flowCross r x m f w base a).cross = Crossing.unchanged x 0 ∧
    (send r w base p).view = base := by
  rw [executed ok]
  exact ⟨CrossingResidual.path_failure (started ok) rfl (normal a _) bad,
    FlowInterfaceRoute.unchanged bad⟩

theorem success (ok : Crossing.plan r x m f = .ok p) (done : (send r w base p).code = 0) :
    let y := flowCross r x m f w base a
    y.targets = [] ∧ y.attempts = [] ∧ ∀ side, Crossing.drops y side = [] := by
  have quiet : (send r w base p).removable = [] := FlowInterfaceRoute.hidden done
  rw [executed ok,Crossing.run,started ok]
  simp [answered,Crossing.invoke,reply,keys,quiet,
    CrossingErase.observe,Crossing.calls,Crossing.scan,Crossing.drops]

theorem exhausted {n : Amount}
    (ok : Crossing.plan r x m f = .ok p) (done : (send r w base p).code = 0)
    (last : a.balance (send r w base p).view = some n)
    (restricted : p.allow = false) (empty : n.positive = false) :
    (flowCross r x m f w base a).cross = ⟨0,Crossing.clear x.pays,Crossing.clear x.gets⟩ := by
  rw [executed ok]
  exact CrossingResidual.exhausted (started ok) rfl (normal a _) done last restricted empty

theorem scaled {n : Amount}
    (ok : Crossing.plan r x m f = .ok p) (done : (send r w base p).code = 0)
    (last : a.balance (send r w base p).view = some n)
    (left : p.allow = true ∨ n.positive = true) :
    (flowCross r x m f w base a).cross =
      (Crossing.scale x m p.rate (reply a (send r w base p))).getD (Crossing.unchanged x 144) := by
  rw [executed ok]
  exact CrossingResidual.after_scale (started ok) rfl (normal a _) done last left

end XRPL.FlowInterfaceCrossing
