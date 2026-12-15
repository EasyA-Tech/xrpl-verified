import PaymentBranch
import RippleTerms

namespace XRPL.PaymentDecision
open OfferCreate (Amount)
open FlowInterface (Output)
open RippleCalculate (Call)
open PaymentBranch
variable {x : Call} {f : Facts} {m : Option Amount} {want n : Amount} {y : Output}

theorem untouched (bad : f.deposit ≠ 0) :
    run f x m = ⟨f.deposit,false,none,none⟩ := by simp [run,bad]

theorem application :
    (run f x m).output = some y ↔ f.deposit = 0 ∧ y = invoke f x := by
  by_cases h : f.deposit = 0
  · simp [run,h,applied,eq_comm]
  simp [untouched h,h]

theorem deferred (h : f.deposit = 0) (exc : f.flow (RippleCalculate.packet x f.rate) = none) :
    run f x m = ⟨144,false,none,some (FlowInterface.failed f.base 144)⟩ := by
  rw [run,if_neg (by simp [h]),invoke,RippleTerms.overrun exc]
  rfl

theorem retry_rule (auth : f.deposit = 0) (bad : retry (invoke f x).code = true) :
    run f x m = ⟨128,false,none,some (invoke f x)⟩ := by
  have nonzero : (invoke f x).code ≠ 0 := by simp [retry] at bad;omega
  simp [run,auth,finish,nonzero,remap,bad]

theorem no_retry (auth : f.deposit = 0) : retry (run f x m).code = false := by
  rw [run,if_neg (by simp [auth]),finish]
  split
  · split <;> rfl
  exact retries _

theorem minimum_failure (h : y.code = 0) (d : equal y.actualOut want = false)
    (u : below m y.actualOut = some true) :
    finish want m y = ⟨101,false,none,some y⟩ := by simp [finish,h,d,u]

theorem shortfall (h : y.code = 0) :
    ((finish want m y).code = 101 ↔
      equal y.actualOut want = false ∧ below m y.actualOut = some true) := by
  cases eq : equal y.actualOut want <;>
    rcases e : below m y.actualOut with _|(_|_) <;> simp [finish,h,eq,e,remap,retry]

theorem done : Accepted (finish want m y) ↔ y.code = 0 ∧
    (equal y.actualOut want = true ∨ below m y.actualOut = some false) := by
  by_cases h : y.code = 0
  · cases eq : equal y.actualOut want <;>
      rcases e : below m y.actualOut with _|(_|_) <;>
      simp [Accepted,finish,h,eq,e,remap,retry]
  simp [Accepted,finish,h,no_new_success]

theorem accepted : Accepted (run f x m) ↔ f.deposit = 0 ∧ (invoke f x).code = 0 ∧
    (equal (invoke f x).actualOut x.deliver = true ∨
      below m (invoke f x).actualOut = some false) := by
  by_cases h : f.deposit = 0
  · simp [run,h,done]
  simp [Accepted,untouched h,h]

theorem supplied : Accepted (run f x m) ↔ f.deposit = 0 ∧
    ∃ z, f.flow (RippleCalculate.packet x f.rate) = some z ∧ z.code = 0 ∧
      (equal z.actualOut x.deliver = true ∨ below m z.actualOut = some false) := by
  rw [accepted,invoke]
  cases h : f.flow (RippleCalculate.packet x f.rate) <;>
    simp [RippleCalculate.run,h,FlowInterface.failed]

theorem note :
    (finish want m y).delivered = some n ↔
    y.code = 0 ∧ equal y.actualOut want = false ∧ below m y.actualOut = some false ∧
      y.actualOut = n := by
  by_cases h : y.code = 0
  · cases d : equal y.actualOut want <;>
      rcases e : below m y.actualOut with _|(_|_) <;> simp [finish,h,d,e]
  simp [finish,h]

theorem metadata :
    (run f x m).delivered = some n ↔ Accepted (run f x m) ∧
      equal (invoke f x).actualOut x.deliver = false ∧ (invoke f x).actualOut = n := by
  rw [accepted]
  by_cases h : f.deposit = 0
  · cases d : equal (invoke f x).actualOut x.deliver <;> simp [run,h,note,d,and_assoc]
  simp [run,h]

end XRPL.PaymentDecision
