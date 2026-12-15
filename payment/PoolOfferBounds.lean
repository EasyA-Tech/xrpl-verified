import PoolOffer

/-! Typed consumption and exact return conditions for the invariant. -/
namespace XRPL.PoolOfferBounds
open PoolOffer
open PoolSwap (Amount Kind valid)
open IouAmount (Config lt)

def value (k : Kind) (a : Amount) :=
  if k = .iou then IouAmountOrder.units a else a.mantissa

def Valid (o : Offer) (p : Pair) := valid o.ki p.pay ∧ valid o.ko p.get
def Within (o : Offer) (u : Pair) :=
  value o.ki u.pay ≤ value o.ki o.amounts.pay ∧ value o.ko u.get ≤ value o.ko o.amounts.get

variable {c : Config} {k : Kind} {a b : Amount} {o : Offer} {u v : Pair}

theorem lt_same (p : a.exponent = b.exponent) :
    lt a b = true ↔ a.mantissa < b.mantissa := by
  simp [lt,p,CommonStages.ite_eq_iff]
  (repeat' split) <;> omega

theorem order (ha : valid k a) (hb : valid k b) :
    lt a b = true ↔ value k a < value k b := by
  by_cases eq : k = .iou
  · simp only [valid,value,eq,↓reduceIte] at *
    exact IouAmountOrder.lt_iff ha.2 hb.2
  simp only [valid,value,if_neg eq] at *
  exact lt_same (ha.2.1.trans hb.2.1.symm)

theorem ge (ha : valid k a) (hb : valid k b) :
    lt a b = false ↔ value k b ≤ value k a := by
  rw [Bool.eq_false_iff,Ne,order ha hb,Int.not_lt]

theorem fits_iff (ov : Valid o o.amounts) (uv : Valid o u) :
    fits o u = true ↔ Within o u := by
  simp [fits,Within,ge ov.1 uv.1,ge ov.2 uv.2]

theorem used (ov : Valid o o.amounts) (uv : Valid o u) :
    consume o u = some (true,true) ↔ Within o u := consumed.trans (fits_iff ov uv)

theorem exceeded : consume o u = none ↔ lt o.amounts.pay u.pay = true ∨
    lt o.amounts.get u.get = true := by
  simp [consume,fits]
  cases lt o.amounts.pay u.pay <;> cases lt o.amounts.get u.get <;> simp

theorem refused (bad : consume o u = none) : invariant c o u = some false := by
  have h : fits o u = false := by simpa [consume] using bad
  simp [invariant,h]

theorem balances : changed c o u = some v ↔
    sum c o.ki o.balances.pay u.pay = some v.pay ∧
    diff c o.ko o.balances.get u.get = some v.get := by
  cases v
  simp [changed,Option.bind_eq_bind,Option.bind_eq_some]

theorem overflow : invariant c o u = none ↔
    fits o u = true ∧ changed c o u = none := by
  cases h : fits o u <;> simp [invariant,h]

theorem accepted : invariant c o u = some true ↔
    fits o u = true ∧ ∃ v, changed c o u = some v ∧ 0 ≤ v.get.mantissa ∧
      passes c (product c o.balances) (product c v) = true := by
  cases h : fits o u <;>
    simp [invariant,h,Option.map_eq_some,CommonStages.ite_eq_iff,and_assoc]

theorem consumes (pass : invariant c o u = some true) : consume o u = some (true,true) :=
  consumed.mpr (accepted.mp pass).1

theorem stable (fit : fits o u = true) (ok : changed c o u = some v)
    (nonneg : 0 ≤ v.get.mantissa)
    (growth : lt (product c v) (product c o.balances) = false) :
    invariant c o u = some true :=
  accepted.mpr ⟨fit,v,ok,nonneg,by simp [passes,growth]⟩

theorem distance (fit : fits o u = true) (ok : changed c o u = some v)
    (nonneg : 0 ≤ v.get.mantissa)
    (decline : lt (product c v) (product c o.balances) = true) :
    invariant c o u = some (relative c (product c o.balances) (product c v)) := by
  simp [invariant,fit,ok,passes,decline,Int.not_lt.mpr nonneg]

theorem rejected (fit : fits o u = true) (ok : changed c o u = some v)
    (nonneg : 0 ≤ v.get.mantissa) :
    invariant c o u = some false ↔
    lt (product c v) (product c o.balances) = true ∧
    relative c (product c o.balances) (product c v) = false := by
  simp [invariant,fit,ok,Int.not_lt.mpr nonneg,passes]

theorem nonzero (hb : 0 ≤ b.mantissa) (h : lt b a = true) : 0 < a.mantissa := by
  by_cases zero : a.mantissa = 0
  · simp [lt,zero,Int.not_lt.mpr hb] at h
  by_cases neg : a.mantissa < 0
  · simp [lt,neg,Int.not_lt.mpr hb] at h
  omega

end XRPL.PoolOfferBounds
