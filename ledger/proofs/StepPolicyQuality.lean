import StepPolicyTip
import Crossing

/-! qualityUpperBound and getQualityFunc dispatch. Arithmetic, including
    construction of a constant QualityFunction, can report exceptions. -/
namespace XRPL.StepPolicyQuality
open StepPolicy (Policy Book one transfers)
open StepPolicyTip (Tip)
open Crossing (Calc)
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_5_0)

inductive Debt
  | issues
  | redeems
  deriving DecidableEq, Repr

structure Context where
  policy : Policy
  book : Book
  previous : Debt
  ownerPays : Bool
  trIn : Nat
  trOut : Nat

def direction (x : Context) : Debt := if x.ownerPays then .issues else .redeems

def charge (x : Context) (amm : Bool) : Option (Nat × Nat) :=
  if x.policy.crossing && (!amm || (x.policy.amm && x.policy.multi)) then none
  else some (transfers x.policy x.book (x.previous == .redeems)
    (x.ownerPays && !amm && !x.policy.crossing) x.trIn x.trOut)

/-- getRate(outRate,inRate) composed on the left of the offer quality. -/
abbrev Compose := Nat → Nat → Nat → Calc Nat

def fee (c : Compose) (x : Context) (t : Tip) : Calc Nat :=
  match charge x t.isAMM with
  | none => .ok t.quality
  | some (a,b) => c b a t.quality

def catchOverflow (r : Rules) : Calc Nat → Calc (Option Nat)
  | .ok q => .ok (some q)
  | .overflow => if enabled r fixCleanup3_5_0.id then .ok none else .overflow
  | .exception => .exception

def adjusted (r : Rules) (c : Compose) (x : Context) (t : Tip) :=
  catchOverflow r (fee c x t)

def upper (r : Rules) (c : Compose) (x : Context) (t : Option Tip) :
    Calc (Option Nat) × Debt :=
  (t.elim (.ok none) (adjusted r c x),direction x)

def bound (r : Rules) (c : Compose) (x : Context) (v : BookTip.View) (d : Option Nat)
    (gen : StepPolicyTip.Generate) :=
  upper r c x (StepPolicyTip.run x.policy x.book v d r gen)

def parity : Nat := 85 * 2^56 + 10^15

inductive Function
  | constant (q : Nat)
  | curve (id : Nat)
  deriving DecidableEq, Repr

structure Terms where
  constant : Nat → Calc Function
  combine : Function → Function → Calc Function
  amm : Nat → Calc Function

def lift (v : Calc Function) : Calc (Option Function) :=
  match v with
  | .ok f => .ok (some f)
  | .overflow => .overflow
  | .exception => .exception

def applyQ (v : Calc (Option Nat)) (f : Nat → Calc Function) : Calc (Option Function) :=
  match v with
  | .ok none => .ok none
  | .ok (some q) => lift (f q)
  | .overflow => .overflow
  | .exception => .exception

def scale (ops : Terms) (f : Function) (q : Nat) : Calc Function :=
  if q = parity then .ok f else
  match ops.constant q with
  | .ok left => ops.combine left f
  | .exception => .exception
  | .overflow => .overflow

def function (r : Rules) (c : Compose) (x : Context) (ops : Terms) :
    Function → Calc (Option Function)
  | .constant q => applyQ (adjusted r c x ⟨q,false⟩) ops.constant
  | .curve id => applyQ (adjusted r c x ⟨parity,true⟩) (scale ops (.curve id))

def tipFunction (ops : Terms) (t : Tip) : Calc Function :=
  if t.isAMM then ops.amm t.quality else ops.constant t.quality

def getFunction (r : Rules) (c : Compose) (x : Context) (ops : Terms) (t : Option Tip) :
    Calc (Option Function) × Debt :=
  let value := match t with
  | none => .ok none
  | some y =>
    match tipFunction ops y with
    | .ok f => function r c x ops f
    | .overflow => .overflow
    | .exception => .exception
  (value,direction x)

variable {r : Rules} {c : Compose} {x : Context} {t : Tip} {q a b : Nat} {ops : Terms}

theorem direction_iff : direction x = .issues ↔ x.ownerPays = true := by
  cases h : x.ownerPays <;> simp [direction,h]

theorem charge_none (amm : Bool) : charge x amm = none ↔
    x.policy.crossing = true ∧ (amm = false ∨ (x.policy.amm = true ∧ x.policy.multi = true)) := by
  cases amm <;> simp [charge]

theorem payment (pay : x.policy.crossing = false) (amm : Bool) :
    charge x amm = some (transfers x.policy x.book (x.previous == .redeems)
      (x.ownerPays && !amm) x.trIn x.trOut) := by simp [charge,pay]

theorem bypass (cross : x.policy.crossing = true)
    (skip : t.isAMM = false ∨ (x.policy.amm = true ∧ x.policy.multi = true)) :
    adjusted r c x t = .ok (some t.quality) := by
  rw [adjusted,fee,(charge_none _).mpr ⟨cross,skip⟩]
  rfl

theorem amm_out (charged : charge x true = some (a,b)) : b = one := by
  unfold charge at charged
  split at charged
  · contradiction
  · simp [transfers] at charged
    exact charged.2.symm

theorem upper_iff {tip : Option Tip} : (upper r c x tip).1 = .ok (some q) ↔
    ∃ t, tip = some t ∧ fee c x t = .ok q := by
  cases tip with
  | none => simp [upper,Option.elim]
  | some y =>
    cases h : fee c x y <;> simp [upper,Option.elim,adjusted,catchOverflow,h]
    split <;> simp

theorem upper_none {tip : Option Tip} : (upper r c x tip).1 = .ok none ↔
    tip = none ∨ ∃ t, tip = some t ∧ fee c x t = .overflow ∧
      enabled r fixCleanup3_5_0.id = true := by
  cases tip with
  | none => simp [upper,Option.elim]
  | some y =>
    cases h : fee c x y <;> simp [upper,Option.elim,adjusted,catchOverflow,h]

theorem overflow (h : fee c x t = .overflow) :
    adjusted r c x t =
      if enabled r fixCleanup3_5_0.id then .ok none else .overflow := by
  rw [adjusted,h,catchOverflow]

theorem exception (h : fee c x t = .exception) :
    adjusted r c x t = .exception := by rw [adjusted,h,catchOverflow]

theorem curve_identity {id : Nat} (same : adjusted r c x ⟨parity,true⟩ = .ok (some parity)) :
    function r c x ops (.curve id) = .ok (some (.curve id)) := by
  rw [function,same,applyQ,scale,if_pos rfl]
  rfl

theorem combined {id : Nat} {left : Function}
    (cost : adjusted r c x ⟨parity,true⟩ = .ok (some q)) (ne : q ≠ parity)
    (made : ops.constant q = .ok left) :
    function r c x ops (.curve id) = lift (ops.combine left (.curve id)) := by
  rw [function,cost,applyQ,scale,if_neg ne,made]

theorem fixed_adjust {id : Nat}
    (cost : adjusted r c x ⟨id,false⟩ = .ok (some q)) :
    function r c x ops (.constant id) = lift (ops.constant q) := by
  rw [function,cost,applyQ]

theorem crossing_clob (cross : x.policy.crossing = true) (q : Nat) :
    upper r c x (some ⟨q,false⟩) = (.ok (some q),direction x) := by
  exact Prod.ext (bypass (t := ⟨q,false⟩) cross (.inl rfl)) rfl

end XRPL.StepPolicyQuality
