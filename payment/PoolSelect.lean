import PoolFlow

namespace XRPL.PoolSelect
open PoolFlow
open PoolOffer (Offer Pair)
variable {p : Pool} {c : Context} {f : Facts} {b a : Pair} {q : Nat}
  {clob : Option Nat} {o : Offer}

theorem eligible :
    get p c f b clob = some (some o) ↔
    c.iters < 30 ∧ positive b = true ∧ better f b clob = true ∧
      select p c f b clob = some o ∧ positive o.amounts = true := by
  unfold PoolFlow.get
  by_cases i : c.iters ≥ 30
  · simp [i,reached,show ¬c.iters < 30 from by omega]
  simp only [reached,decide_eq_true_eq,if_neg i,show c.iters < 30 from by omega,true_and]
  split
  · simp [positive];omega
  split
  · simp [positive];omega
  have h : positive b = true := by simp [positive];omega
  cases g : better f b clob <;> simp [h]

theorem thrown : get p c f b clob = none ↔ c.iters < 30 ∧
    (b.pay.mantissa < 0 ∨ b.get.mantissa < 0) := by
  unfold PoolFlow.get reached
  (repeat' split) <;> simp_all <;> omega

theorem price : better f b (some q) = true ↔
    f.quality b < q ∧ f.near (f.quality b) q = false := by simp [better]

theorem competitor (pass : get p c f b (some q) = some (some o)) :
    f.quality b < q ∧ f.near (f.quality b) q = false :=
  price.mp (eligible.mp pass).2.2.1

theorem multiple (h : c.multi = true) :
    select p c f b clob = some o ↔
    ∃ a, sequence p c f.config b = some a ∧
      (∀ v, clob = some v → f.quality a ≤ v) ∧
      create p c b a (f.quality a) = o := by
  simp only [select,h,if_true,Option.bind_eq_some,bind]
  apply exists_congr
  intro a
  cases clob <;> simp [← Nat.not_lt]

theorem no_book (h : c.multi = false) : select p c f b none = largest p c f b := by
  simp [select,h]

theorem fallback (h : c.multi = false) :
    select p c f b (some q) = some o ↔
      (∃ a, f.change b q p.fee = some (some a) ∧ create p c b a (f.quality a) = o) ∨
      (f.change b q p.fee = some none ∧ f.fixed = true ∧
       largest p c f b = some o ∧ f.quality o.amounts < q) := by
  rcases u : f.change b q p.fee with _|(_|a)
  · simp [select,h,u]
  · cases d : f.fixed <;> simp [select,h,u,d,bind,Option.bind_eq_some]
  simp [select,h,u]

theorem maximum :
    largest p c f b = some o ↔
    ∃ y, PoolSwap.scaleBy f.config p.ko b.get 99 (-2) .down = some y ∧
      0 < y.mantissa ∧ IouAmount.lt y b.get = true ∧
      ∃ x, PoolSwap.swapOut f.config.scale p.ki p.ko b.pay b.get y p.fee = some x ∧
        create p c b ⟨x,y⟩ (f.quality b) = o := by
  simp [largest,bind,Option.bind_eq_some,and_assoc]

end XRPL.PoolSelect
