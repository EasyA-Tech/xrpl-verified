import FlowInterface

/-! Asset selection, template pair and publication before specializing arithmetic. -/
namespace XRPL.FlowInterfaceRoute
open FlowInterface
open OfferCreate (Asset Amount)

variable {a : Asset} {x : Packet} {base k : Nat} {slots : List Nat} {amount : Amount}
  {build : Query → Build} {engine : Job → Engine}

theorem native : kind a = .xrp ↔ a.native = true := by
  cases a <;> simp [Asset.native,kind]

theorem token : kind a = .mpt ↔ a.token = true := by
  cases a <;> simp [Asset.token,kind]
  split <;> simp

theorem issued : kind a = .iou ↔ a.native = false ∧ a.token = false := by
  cases a <;> simp [Asset.native,Asset.token,kind]

theorem explicit (h : x.sendMax = some amount) :
    input x = amount.asset ∧ (query base x).sendMax = some amount.asset ∧
    (job base x slots).first = kind amount.asset := by simp [job,query,input,h]

theorem implied (h : x.sendMax = none) :
    input x = implicitInput x.source x.deliver.asset ∧ (query base x).sendMax = none ∧
    (job base x slots).first = (job base x slots).last := by
  simp only [job,query,input,h,Option.map_none,true_and]
  cases x.deliver.asset with
  | mpt => exact ⟨rfl,rfl⟩
  | issue c i => by_cases z : c = 0 <;> simp [implicitInput,kind,z,xrp]

theorem derived (h : x.sendMax = none) :
    (kind x.deliver.asset = .xrp → input x = xrp) ∧
    (kind x.deliver.asset = .mpt → input x = x.deliver.asset) ∧
    (∀ c i, x.deliver.asset = .issue c i → c ≠ 0 → input x = .issue c x.source) := by
  rw [(implied (base:=0) (slots:=[]) h).1]
  cases x.deliver.asset with
  | mpt => simp [kind,implicitInput]
  | issue c i => by_cases z : c = 0 <;> simp [kind,implicitInput,z]

theorem tagged (a : Asset) (p : Amount) :
    (tag a p).asset.same a = true ∧ kind (tag a p).asset = kind a ∧
    (tag a p).mantissa = p.mantissa ∧
    (p.mantissa = 0 → (tag a p).negative = false) ∧
    (kind a ≠ .iou → (tag a p).exponent = 0) := by
  cases a with
  | mpt => simp [tag,Asset.same,kind,Asset.native];exact fun h _ => h
  | issue c i => by_cases z : c = 0 <;> simp [tag,Asset.same,kind,xrp,Asset.native,z] <;> exact fun h _ => h

theorem rejected (h : (build (query base x)).code ≠ 0) :
    run base x build engine = failed base (build (query base x)).code := by simp [run,h]

theorem admitted (h : (build (query base x)).code = 0) :
    let j := job base x (build (query base x)).slots
    run base x build engine = finish j (engine j) := by simp [run,h]

theorem ok : (run base x build engine).code = 0 ↔
    (build (query base x)).code = 0 ∧
    (engine (job base x (build (query base x)).slots)).code = 0 := by
  by_cases h : (build (query base x)).code = 0
  · simp [admitted h,finish,h]
  · simp [rejected h,failed,h]

theorem routed (h : (build (query base x)).code = 0) :
    let z := run base x build engine
    z.actualIn.asset.same (input x) = true ∧ z.actualOut.asset.same x.deliver.asset = true ∧
    kind z.actualIn.asset = kind (input x) ∧ kind z.actualOut.asset = kind x.deliver.asset := by
  rw [admitted h]
  let j := job base x (build (query base x)).slots
  obtain ⟨a,b,_⟩ := tagged j.input (engine j).pay
  obtain ⟨c,d,_⟩ := tagged j.output (engine j).get
  exact ⟨a,c,b,d⟩

theorem hidden (h : (run base x build engine).code = 0) :
    (run base x build engine).removable = [] := by
  obtain ⟨good,hit⟩ := ok.mp h
  simp [admitted good,finish,hit]

theorem unchanged (h : (run base x build engine).code ≠ 0) :
    (run base x build engine).view = base := by
  by_cases yes : (build (query base x)).code = 0
  · have bad : (engine (job base x (build (query base x)).slots)).code ≠ 0 :=
      fun hit => h (ok.mpr ⟨yes,hit⟩)
    rw [admitted yes,finish,if_neg bad];rfl
  rw [rejected yes];rfl

end XRPL.FlowInterfaceRoute
