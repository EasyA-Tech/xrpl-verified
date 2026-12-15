import CrossingResidual

/-! Connect the observed path result to the placement decision and
    distinguish the two quoted price directions. -/
namespace XRPL.CrossingDecision
open Crossing
open CrossingCleanup (Normal)
open CrossingPrice (Launch)
open OfferCreate (Packet flag)
open OfferDecision (initial apply outcome expired remainder crossed placed stop kill)
open Activation (Rules)
variable {r : Rules} {x : Packet} {m : Math} {f : Facts} {p : Plan} {z : Reply}
  {app : OfferDecision.Facts} {close : Nat} {cancel : Int}

def Before (r : Rules) (x : Packet) (app : OfferDecision.Facts) (close : Nat) (cancel : Int) :=
  expired x close = false ∧ cancel = 0 ∧ (OfferDecision.initial r x app).stopped = false

def ready (r : Rules) (x : Packet) (m : Math) (f : Facts) (app : OfferDecision.Facts) :=
  let c := (run r (input r x app) m f).cross
  CrossingResidual.Success r (input r x app) m f ∧
  c.pays.positive = true ∧ c.gets.positive = true

theorem applied (before : Before r x app close cancel) :
    apply r x (Crossing.bind r x m f app) close cancel =
      outcome r x (Crossing.bind r x m f app) := by
  simp [apply,before.1,before.2.1,Crossing.initial,before.2.2]

theorem placed_iff :
    (apply r x (Crossing.bind r x m f app) close cancel).place = true ↔
      Before r x app close cancel ∧ ready r x m f app ∧
      OfferDecision.Rest r x (Crossing.bind r x m f app) := by
  rw [OfferDecision.place_iff]
  simp only [OfferDecision.Placement,Before,ready,OfferDecision.Positive,
    ← CrossingResidual.success_iff,Crossing.initial,and_assoc]
  rfl

theorem failed (before : Before r x app close cancel)
    (fail : (run r (input r x app) m f).cross.code ≠ 0) :
    apply r x (Crossing.bind r x m f app) close cancel =
      stop (run r (input r x app) m f).cross.code := by
  rw [applied before]
  have first : (run r (input r x app) m f).cross.code ≠ 105 := by
    rcases CrossingResidual.failure fail with eq|eq <;> simp [eq,unchanged]
  rw [outcome,if_neg (fun h => first h.1),
    if_pos (show (Crossing.bind r x m f app).flow.code ≠ 0 from fail)]
  rfl

theorem issuer_assets :
    (Crossing.bind r x m f app).flow.pays.asset = (OfferDecision.initial r x app).pays.asset ∧
    (Crossing.bind r x m f app).flow.gets.asset = (OfferDecision.initial r x app).gets.asset :=
  CrossingResidual.assets (r := r) (x := input r x app) (m := m) (f := f)

theorem every_placement (h : (apply r x (Crossing.bind r x m f app) close cancel).place = true) :
    ∃ p z, Launch r (input r x app) m f p ∧ f.response = some z ∧
      Normal z.removable ∧ (run r (input r x app) m f).request = some p.request ∧
      p.request.partialPayment = true ∧ p.request.domain = x.domain := by
  obtain ⟨_,⟨⟨p,z,launched,reply,ok,_⟩,_⟩,rest⟩ := placed_iff.mp h
  have started := CrossingPrice.launch_iff.mpr launched
  obtain ⟨_,_,_,_,scope,_,partialPay,_⟩ := CrossingRequest.settings started
  exact ⟨p,z,launched,reply,ok,CrossingRequest.launch started,partialPay.mpr rest.1,scope⟩

theorem failed_path_unfilled (started : plan r (input r x app) m f = .ok p)
    (reply : f.response = some z) (ok : Normal z.removable) (failed : z.code ≠ 0) :
    crossed r x (Crossing.bind r x m f app) = false := by
  have same := CrossingResidual.path_failure started reply ok failed
  rw [crossed,Crossing.initial]
  simp only [Crossing.bind,same,unchanged]
  simp [input]

theorem failed_path_limited (before : Before r x app close cancel)
    (started : plan r (input r x app) m f = .ok p)
    (reply : f.response = some z) (ok : Normal z.removable) (failed : z.code ≠ 0)
    (pos : (input r x app).pays.positive = true ∧ (input r x app).gets.positive = true)
    (limited : flag x 0x40000 = true ∨ flag x 0x20000 = true) :
    apply r x (Crossing.bind r x m f app) close cancel = kill := by
  have same := CrossingResidual.path_failure started reply ok failed
  have clean : OfferDecision.Positive (Crossing.bind r x m f app) := by
    rw [OfferDecision.Positive,Crossing.bind]
    simp only [same,unchanged,true_and]
    exact pos
  rw [applied before,OfferDecision.positive clean,remainder,
    failed_path_unfilled started reply ok failed]
  rcases limited with fok|ioc
  · rw [if_pos fok]
  · rw [if_pos ioc]
    split <;> rfl

theorem tick_and_threshold {env : OfferRate.Arithmetic}
    (shared : m.quality = OfferRate.rate env)
    (observed : OfferRate.observe env x (OfferDecision.version r) = some app.tick)
    (live : (OfferDecision.initial r x app).stopped = false)
    (started : plan r (input r x app) m f = .ok p) (fee : p.rate = one) :
    let a := input r x app
    (OfferDecision.initial r x app).quality = m.quality a.gets a.pays ∧
    p.request.threshold =
      passive (Activation.enabled r AmendmentTable.fixCleanup3_5_0.id) (flag x 0x10000)
        (m.quality a.pays a.gets) := by
  refine ⟨?_,CrossingRequest.normal_price started fee⟩
  rw [shared]
  exact OfferRate.computed observed live

end XRPL.CrossingDecision
