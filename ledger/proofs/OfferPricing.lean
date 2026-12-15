import OfferRate
import OfferDecision

/-! Price arithmetic at the placement boundary. The rate uses the tick-adjusted
    pre-cross amounts, while the transfer charge uses the post-cross remainder. -/
namespace XRPL.OfferPricing
open OfferCreate (Packet flag)
open OfferDecision (Facts Result initial version expired blocked crossed Rest Positive
  CanAdd Placement limited outcome remainder)
open OfferFee (cap one)
open OfferRate (Arithmetic)
open Activation (Rules)

def Ready (r : Rules) (x : Packet) (f : Facts) (close : Nat) (cancel : Int) :=
  expired x close = false ∧ cancel = 0 ∧ (initial r x f).stopped = false ∧ Positive f ∧
  flag x 0x40000 = false ∧ flag x 0x20000 = false ∧ f.creator = true ∧
  f.reserve ≤ f.preFee ∧ CanAdd x f

def Sized (f : Facts) := f.flow.pays.asset.token = true → f.flow.pays.mantissa ≤ cap

def FeeFits (f : Facts) :=
  f.flow.pays.asset.token = true → f.flow.pays.mantissa * f.rate ≤ cap * one

def Represented (env : Arithmetic) (r : Rules) (x : Packet) (f : Facts) :=
  let z := initial r x f
  z.gets.mantissa ≠ 0 ∧
    ∃ q, env.quotient z.pays z.gets = some q ∧ q.m ≠ 0

variable {r : Rules} {x : Packet} {f : Facts} {close : Nat} {cancel : Int}
  {env : Arithmetic}

theorem filter (live : version r = true) (fit : Sized f) :
    blocked r x f = false ↔ (initial r x f).quality ≠ 0 ∧ FeeFits f := by
  rw [blocked,live]
  by_cases token : f.flow.pays.asset.token = true
  · exact OfferFee.passes_iff (fit token)
  · have off := Bool.eq_false_iff.mpr token
    simp [off,FeeFits,OfferFee.blocked,OfferFee.cannotRest]

theorem place_price (live : version r = true) (fit : Sized f) :
    (OfferDecision.apply r x f close cancel).place = true ↔
      Ready r x f close cancel ∧ (initial r x f).quality ≠ 0 ∧ FeeFits f := by
  rw [OfferDecision.place_iff,Placement,Rest,filter live fit,Ready]
  constructor
  · rintro ⟨e,c,s,p,k,i,⟨q,a⟩,b,u,d⟩
    exact ⟨⟨e,c,s,p,k,i,b,u,d⟩,q,a⟩
  · rintro ⟨⟨e,c,s,p,k,i,b,u,d⟩,q,a⟩
    exact ⟨e,c,s,p,k,i,⟨q,a⟩,b,u,d⟩

theorem represented (well : OfferRate.Well env)
    (obs : OfferRate.observe env x (version r) = some f.tick)
    (go : (initial r x f).stopped = false) :
    (initial r x f).quality ≠ 0 ↔ Represented env r x f := by
  have cost : (initial r x f).quality =
      OfferRate.rate env (initial r x f).gets (initial r x f).pays :=
    OfferRate.computed obs go
  rw [cost,OfferRate.rate,Ne,OfferRate.rate_zero _ (well _ _)]
  simp only [Represented,not_or]
  cases e : env.quotient (initial r x f).pays (initial r x f).gets <;> simp

theorem exact (live : version r = true) (fit : Sized f) (well : OfferRate.Well env)
    (obs : OfferRate.observe env x (version r) = some f.tick) :
    (OfferDecision.apply r x f close cancel).place = true ↔
      Ready r x f close cancel ∧ Represented env r x f ∧ FeeFits f := by
  rw [place_price live fit]
  apply and_congr_right
  intro ready
  rw [represented well obs ready.2.2.1]

theorem quality_at_placement (live : version r = true) (fit : Sized f)
    (well : OfferRate.Well env) (obs : OfferRate.observe env x (version r) = some f.tick)
    (placed : (OfferDecision.apply r x f close cancel).place = true) :
    ∃ a, env.quotient (initial r x f).pays (initial r x f).gets = some a ∧
      OfferRate.Normal a ∧ OfferRate.decode (initial r x f).quality = a ∧
      OfferQuality.Bounded (initial r x f).quality := by
  obtain ⟨ready,⟨nz,a,quot,n⟩,_⟩ := (exact live fit well obs).mp placed
  have go := ready.2.2.1
  have good := well _ _ _ quot n
  have cost : (initial r x f).quality =
      OfferRate.rate env (initial r x f).gets (initial r x f).pays :=
    OfferRate.computed obs go
  refine ⟨a,quot,good,?_,OfferRate.placement_rate well obs go⟩
  rw [cost,OfferRate.rate,quot]
  simp only [OfferRate.getRate,nz,n,↓reduceIte,OfferRate.inverse good]

theorem charge_at_placement (live : version r = true) (fit : Sized f)
    (token : f.flow.pays.asset.token = true)
    (placed : (OfferDecision.apply r x f close cancel).place = true) :
    let amount := f.flow.pays.mantissa
    OfferFee.tryMulRatio amount f.rate = some (Exchange.charge amount f.rate) ∧
    Exchange.charge amount f.rate ≤ Exchange.maxAmount := by
  have enough := ((place_price live fit).mp placed).2.2 token
  refine ⟨?_,(OfferFee.charge_le _ _ cap).mpr enough⟩
  rw [OfferFee.ratio_cases,if_pos enough]

theorem blocked_result (live : version r = true) (fit : Sized f)
    (base : Ready r x f close cancel)
    (bad : (initial r x f).quality = 0 ∨ ¬FeeFits f) :
    OfferDecision.apply r x f close cancel = limited (crossed r x f) := by
  obtain ⟨exp,c,go,pos,k,i,_⟩ := base
  have stop : blocked r x f = true := by
    cases pass : blocked r x f with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨q,a⟩ := (filter live fit).mp pass
      exact bad.elim q (fun h => h a)
  simp [OfferDecision.apply,exp,c,go,OfferDecision.positive pos,remainder,k,i,stop]

end XRPL.OfferPricing
