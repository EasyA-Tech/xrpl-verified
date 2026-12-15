import FlowInterfaceRoute
import CrossingAmounts

/-! Specialize the generic flow invocation to exact XRP and MPT amounts.
    A negative send maximum still supplies its asset to the path builder. -/
namespace XRPL.FlowInterfaceIntegral
open FlowInterface
open OfferCreate (Amount Asset)
open Activation (Rules enabled)
open AmendmentTable (fixFillOrKill fixCleanup3_5_0 featureMPTokensV2)

structure World where
  build : Query → Build
  market : Job → FlowEngine.Observe
  cleanup : Job → FlowCleanup.Query
  other : Job → Engine

def whole (a : Amount) :=
  (a.asset.native || a.asset.token) && a.exponent == 0 && decide (a.mantissa < 2^63) &&
    (!a.negative || a.mantissa != 0)

def normalized (x : Packet) :=
  whole x.deliver && !x.deliver.negative && x.sendMax.all whole

def value (a : Amount) : Int :=
  if a.negative then -(a.mantissa : Int) else a.mantissa

def maximum (x : Packet) :=
  FlowEngine.normalize (x.sendMax.map value)

def config (r : Rules) (x : Packet) : FlowRound.Config :=
  ⟨⟨x.deliver.mantissa,maximum x,x.partialPayment,x.mode,enabled r fixFillOrKill.id,x.threshold⟩,
    enabled r fixCleanup3_5_0.id,enabled r featureMPTokensV2.id⟩

def full (r : Rules) (w : World) (j : Job) :=
  FlowEngine.run (config r j.packet) (w.market j) (w.cleanup j) j.base j.slots

def exit (r : Rules) (w : World) (j : Job) :=
  FlowEngine.execute (config r j.packet) (w.market j) (w.cleanup j) j.base j.slots

def amount (a : Asset) (n : Nat) : Amount := ⟨a,n,false,0⟩

def restore (j : Job) (a : FlowFinish.Result) : Engine :=
  ⟨a.code,amount j.input a.amount.pay,amount j.output a.amount.get,a.sandbox,a.permanent⟩

def engine (r : Rules) (w : World) (j : Job) :=
  if normalized j.packet then restore j (full r w j) else w.other j

def flow (r : Rules) (w : World) (base : Nat) (x : Packet) :=
  run base x w.build (engine r w)

def current (w : World) (base : Nat) (x : Packet) :=
  job base x (w.build (query base x)).slots

def wrap (j : Job) (z : FlowFinish.Output) : Output :=
  ⟨z.code,tag j.input (amount j.input z.amount.pay),tag j.output (amount j.output z.amount.get),
   z.view,z.removable⟩

variable {r : Rules} {w : World} {base k : Nat} {a : Amount} {x : Packet} {j : Job}

theorem exact_amount (ok : whole a = true) :
    CrossingAmounts.Whole a ∧ a.mantissa < 2^63 ∧ kind a.asset ≠ .iou ∧
    Crossing.signed a = value a * 10^100 := by
  simp only [whole,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨asset,e⟩,m⟩,sign⟩ := ok
  have valid : CrossingAmounts.Whole a := ⟨e,by omega,fun zero => by simpa using sign.resolve_right (by simp [zero])⟩
  refine ⟨valid,m,?_,CrossingAmounts.whole_exact valid⟩
  intro impossible
  obtain ⟨n,t⟩ := FlowInterfaceRoute.issued.mp impossible
  simp [n,t] at asset

theorem typed (ok : normalized x = true) :
    kind (input x) ≠ .iou ∧ kind x.deliver.asset ≠ .iou ∧
      x.deliver.negative = false ∧ x.deliver.mantissa < 2^63 := by
  simp only [normalized,Bool.and_eq_true,Bool.not_eq_true] at ok
  obtain ⟨_,width,good,_⟩ := exact_amount ok.1.1
  refine ⟨?_,good,by simpa using ok.1.2,width⟩
  cases h : x.sendMax with
  | none =>
    have same : kind (input x) = kind x.deliver.asset :=
      (FlowInterfaceRoute.implied (base:=0) (slots:=[]) h).2.2
    rw [same];exact good
  | some m =>
    rw [input,h]
    exact (exact_amount (a:=m) (by simpa [h] using ok.2)).2.2.1

theorem present : maximum x = some k ↔ ∃ a, x.sendMax = some a ∧ value a = k := by
  simp [maximum,FlowEngine.present]

theorem negative (h : x.sendMax = some a) (lt : value a < 0) :
    maximum x = none ∧ input x = a.asset ∧ (query base x).sendMax = some a.asset := by
  simp [maximum,h,FlowEngine.normalize,lt,input,query]

theorem zero_limit (h : x.sendMax = some a) (eq : value a = 0) :
    maximum x = some 0 := present.mpr ⟨a,h,eq⟩

theorem positive (h : x.sendMax = some a) (pos : a.negative = false) :
    maximum x = some a.mantissa := present.mpr ⟨a,h,by simp [value,pos]⟩

theorem absent (h : x.sendMax = none) : maximum x = none := by simp [maximum,h,FlowEngine.normalize]

theorem publication (j : Job) (z : FlowFinish.Result) :
    finish j (restore j z) = wrap j (FlowFinish.publish j.base z) := by
  by_cases ok : z.code = 0 <;> simp [finish,restore,wrap,FlowFinish.publish,ok]

theorem active (valid : normalized x = true) (ready : (w.build (query base x)).code = 0) :
    let req := current w base x
    flow r w base x = wrap req (FlowFinish.publish base (full r w req)) := by
  unfold flow
  rw [FlowInterfaceRoute.admitted ready]
  let req := current w base x
  change finish req (engine r w req) = _
  rw [engine,if_pos (show normalized req.packet = true from valid),publication]
  rfl

theorem other (bad : normalized x = false) :
    flow r w base x = run base x w.build w.other := by
  by_cases ok : (w.build (query base x)).code = 0
  · rw [flow,FlowInterfaceRoute.admitted ok,FlowInterfaceRoute.admitted ok]
    simp [engine,job,bad]
  rw [flow,FlowInterfaceRoute.rejected ok,FlowInterfaceRoute.rejected ok]

theorem success (valid : normalized x = true) :
    let req := current w base x
    let z := exit r w req
    (flow r w base x).code = 0 ↔
    (w.build (query base x)).code = 0 ∧ z.reason = .finished ∧
      FlowFinish.Complete (config r x).terms z.state.totals := by
  rw [flow,FlowInterfaceRoute.ok]
  have eq : (engine r w (current w base x)).code = (full r w (current w base x)).code := by
    rw [engine,if_pos (show normalized (current w base x).packet = true from valid)];rfl
  unfold current at eq
  rw [eq]
  exact and_congr_right (fun _ => FlowOutcome.ok)

theorem commit (valid : normalized x = true) (hit : (flow r w base x).code = 0) :
    let req := current w base x
    let z := (exit r w req).state
    (full r w req).sandbox = some z.ledger.view ∧
    flow r w base x = wrap req ⟨0,z.totals,z.ledger.view,[]⟩ := by
  obtain ⟨ready,why,complete⟩ := (success valid).mp hit
  have ok : (full r w (current w base x)).code = 0 := FlowOutcome.ok.mpr ⟨why,complete⟩
  refine ⟨FlowOutcome.sandbox ok,?_⟩
  rw [active valid ready]
  exact congrArg (wrap _) (FlowOutcome.published ok)

theorem rollback (valid : normalized x = true) (ready : (w.build (query base x)).code = 0)
    (bad : (flow r w base x).code ≠ 0) :
    let req := current w base x
    let z := flow r w base x
    z.view = base ∧ z.removable = (exit r w req).state.ledger.permanent ∧
      (full r w req).sandbox = none := by
  have no : (full r w (current w base x)).code ≠ 0 :=
    fun h => bad ((success valid).mpr ⟨ready,FlowOutcome.ok.mp h⟩)
  rw [active valid ready]
  exact FlowOutcome.rollback no

end XRPL.FlowInterfaceIntegral
