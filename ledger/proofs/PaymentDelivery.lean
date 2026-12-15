import PaymentFlow

namespace XRPL.PaymentDelivery
open RouteFactory (Env)
open RouteSlots (Services)
open ApplyPayment (Packet partialAllowed)
open PaymentFlow
open PaymentApply (Accepted)
open FlowInterfaceIntegral (normalized)
open PaymentMinimum (Whole)
open RippleCalculate (same)

variable {e : Env} {w : Services} {x : Packet} {f : PaymentApply.Facts} {m : OfferCreate.Amount}

theorem tag (a : OfferCreate.Asset) (n : Nat) :
    let b := FlowInterface.tag a (FlowInterfaceIntegral.amount a n)
    same b.asset a = true ∧ Whole b := by
  cases a with
  | issue c i =>
    by_cases h : c = 0 <;> simp [FlowInterface.tag,FlowInterfaceIntegral.amount,
      OfferCreate.Asset.native,h,same,FlowInterface.xrp,Whole]
  | mpt => simp [FlowInterface.tag,FlowInterfaceIntegral.amount,
      OfferCreate.Asset.native,same,Whole]

theorem typed (valid : normalized (wire x f) = true) (hit : (result e w x f).code = 0) :
    same (result e w x f).actualOut.asset x.amount.asset = true ∧
    Whole (result e w x f).actualOut ∧ Whole x.amount := by
  have eq := (FlowInterfaceIntegral.commit (r:=e.rules) (w:=RouteSlots.world e w)
    (base:=f.paths.base) valid hit).2
  have shape : Whole x.amount := by
    simp only [normalized,FlowInterfaceIntegral.whole,Bool.and_eq_true,Bool.not_eq_true,
      beq_iff_eq] at valid
    exact ⟨valid.1.1.1.1.2,(FlowInterfaceIntegral.typed (x:=wire x f) (by simpa only [normalized,FlowInterfaceIntegral.whole,Bool.and_eq_true,Bool.not_eq_true,beq_iff_eq] using valid)).2.2.1⟩
  unfold result RouteSlots.execute
  rw [eq]
  have t := tag x.amount.asset (ledger e w x f).totals.get
  exact ⟨t.1,t.2,shape⟩

theorem partial_fill (valid : normalized (wire x f) = true) (hit : (result e w x f).code = 0)
    (pos : 0 < x.amount.mantissa) :
    let n := (result e w x f).actualOut.mantissa
    0 < n ∧ n ≤ x.amount.mantissa ∧ (n < x.amount.mantissa → partialAllowed x = true) := by
  have h := FlowInterfaceBounds.complete (w:=RouteSlots.world e w) (r:=e.rules)
    (base:=f.paths.base) valid hit
  have le : (result e w x f).actualOut.mantissa ≤ x.amount.mantissa := h.2.1
  cases p : partialAllowed x with
  | true =>
    have k : (wire x f).partialPayment = true := p
    exact ⟨FlowInterfaceBounds.partial_fill (w:=RouteSlots.world e w) (r:=e.rules)
      (base:=f.paths.base) valid hit k pos,le,fun _ => rfl⟩
  | false =>
    have k : (wire x f).partialPayment = false := p
    have need : FlowFinish.needOutput (FlowInterfaceIntegral.config e.rules (wire x f)).terms = true :=
      by simp [FlowFinish.needOutput,FlowInterfaceIntegral.config,k,show (wire x f).mode = .payment from rfl]
    have exactOut : (result e w x f).actualOut.mantissa = x.amount.mantissa := h.2.2.1 need
    exact ⟨by rw [exactOut];exact pos,le,fun lt => False.elim ((Nat.ne_of_lt lt) exactOut)⟩

theorem chain {a b c : OfferCreate.Asset} (u : same a b = true) (v : same b c = true) :
    same a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [same]

theorem enough (h : Ready e x f) (valid : normalized (wire x f) = true)
    (min : x.deliverMin = some m) (asset : same x.amount.asset m.asset = true)
    (whole : Whole m) (order : m.mantissa ≤ x.amount.mantissa) :
    Accepted (apply e w x f) ↔ (result e w x f).code = 0 ∧
      m.mantissa ≤ (result e w x f).actualOut.mantissa := by
  by_cases hit : (result e w x f).code = 0
  · obtain ⟨u,v,y⟩ := typed valid hit
    rw [branch h,min]
    exact PaymentMinimum.floor u (chain u asset) v y whole order
  simp [accepted h,hit]

theorem no_min (h : Ready e x f) (min : x.deliverMin = none) :
    Accepted (apply e w x f) ↔ (result e w x f).code = 0 := by
  simp [accepted h,min,PaymentBranch.below]

theorem delivered (h : Ready e x f) (valid : normalized (wire x f) = true)
    (ok : Accepted (apply e w x f)) (pos : 0 < x.amount.mantissa) :
    let z := result e w x f
    let n := z.actualOut.mantissa
    (apply e w x f).delivered = (if n < x.amount.mantissa then some z.actualOut else none) ∧
      ((apply e w x f).delivered.isSome = true → partialAllowed x = true) := by
  have hit := ((accepted h).mp ok).1
  have k := (partial_fill valid hit pos).2
  obtain ⟨u,v,y⟩ := typed valid hit
  have a := (accepted h).mp ok
  rw [branch h]
  by_cases less : (result e w x f).actualOut.mantissa < x.amount.mantissa
  · have ne : PaymentBranch.equal (result e w x f).actualOut x.amount ≠ true :=
      fun eq => (Nat.ne_of_lt less) ((PaymentMinimum.integral_eq u v y).mp eq)
    have m := a.2.resolve_left ne
    simp [PaymentBranch.finish,hit,ne,m,less,k.2 less]
  have eq := (PaymentMinimum.integral_eq u v y).mpr (Nat.le_antisymm k.1 (Nat.le_of_not_lt less))
  simp [PaymentBranch.finish,eq,less]

end XRPL.PaymentDelivery
