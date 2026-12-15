import RippleCalculate
import FlowInterfaceBounds

namespace XRPL.RippleTerms
open RippleCalculate
open OfferCreate (Amount Asset)
open FlowInterface (Packet Output)
variable {x : Call} {rate base : Nat} {flow : Packet → Option Output}

theorem identity (a : Asset) : same a a = true := by cases a <;> simp [same]

theorem symmetric (a b : Asset) : same a b = same b a := by
  cases a <;> cases b <;> simp [same,BEq.comm]

theorem currency (c d a b : Nat) :
    same (.issue c a) (.issue d b) = true ↔ c = d := by simp [same]

theorem mpt (k l a b : Nat) :
    same (.mpt k a) (.mpt l b) = true ↔ k = l ∧ a = b := by simp [same]

theorem omitted : limit x = none ↔ x.maximum.negative = true ∧ x.maximum.mantissa ≠ 0 ∧
    same x.maximum.asset x.deliver.asset = true ∧ x.maximum.asset.issuer = x.source := by
  simp [limit,neg,and_assoc]

theorem explicit {a : Amount} : limit x = some a ↔
    (x.maximum.negative = false ∨ x.maximum.mantissa = 0 ∨
     same x.maximum.asset x.deliver.asset = false ∨ x.maximum.asset.issuer ≠ x.source) ∧
    x.maximum = a := by
  simp [limit,neg,or_assoc]

theorem positive (h : x.maximum.negative = false) : limit x = some x.maximum :=
  explicit.mpr ⟨.inl h,rfl⟩

theorem zero (h : x.maximum.mantissa = 0) : limit x = some x.maximum :=
  explicit.mpr ⟨.inr (.inl h),rfl⟩

theorem optional {k : Nat} : (packet x rate).threshold = some k ↔
    (x.options.getD {}).limitQuality = true ∧ x.maximum.negative = false ∧
    x.maximum.mantissa ≠ 0 ∧ rate = k := by simp [packet,threshold,Amount.positive,and_assoc]

theorem defaults (h : x.options = none) :
    (packet x rate).defaultPath = true ∧ (packet x rate).partialPayment = false ∧
    (packet x rate).threshold = none := by simp [packet,threshold,h]

theorem open_independent (u : Input) (b : Bool) :
    packet {x with options := some {u with isOpen := b}} rate =
    packet {x with options := some u} rate := rfl

theorem quality (x : Call) (r : Option OfferRate.Raw) :
    let v := OfferRate.getRate x.deliver r
    (packet x v).threshold = some v ↔
      (x.options.getD {}).limitQuality = true ∧ x.maximum.positive = true := by
  simp [optional,Amount.positive]

theorem overrun (h : flow (packet x rate) = none) :
    run base x rate flow = ⟨144,FlowInterface.zero,FlowInterface.zero,base,[]⟩ :=
  by simp [run,h,FlowInterface.failed]

theorem normal {y : Output} (h : flow (packet x rate) = some y) :
    run base x rate flow = y := by simp [run,h]

theorem spend (h : x.maximum.negative = false) :
    FlowInterfaceIntegral.maximum (packet x rate) = some x.maximum.mantissa :=
  FlowInterfaceIntegral.positive (positive h) h

theorem unlimited (h : x.maximum.negative = true) (n : x.maximum.mantissa ≠ 0) :
    FlowInterfaceIntegral.maximum (packet x rate) = none := by
  by_cases d : limit x = none
  · simp [FlowInterfaceIntegral.maximum,packet,d,FlowEngine.normalize]
  have e : limit x = some x.maximum := by unfold limit at *; split <;> simp_all
  exact (FlowInterfaceIntegral.negative (base:=0) (x:=packet x rate) e
    (by simp [FlowInterfaceIntegral.value,h];omega)).1

theorem request (x : Call) (rate base : Nat) :
    let y := FlowInterface.query base (packet x rate)
    y.mode = .payment ∧ y.ownerPays = false ∧ y.paths = x.paths ∧
    y.domain = x.domain ∧ y.source = x.source ∧ y.destination = x.destination ∧
    y.deliver = x.deliver.asset ∧ y.sendMax = (limit x).map Amount.asset :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end XRPL.RippleTerms
