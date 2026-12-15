import StepPolicyCompose
import StepPolicyTransfer
import BookStepTrace

/-! Connect callback eligibility to the fee and asset views. Transfer
    rates are read once. Every listed offer has its own trade snapshot. -/
namespace XRPL.StepPolicyLink
open BookStep (Offer Context Math State Call Next run charges)
open BookStepTrace (listed)
open StepPolicyFees (Bounded Range base final)
open StepPolicyQuality (charge)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2)

def quote (c : Context) : StepPolicyQuality.Context :=
  ⟨c.policy,c.book,if c.redeems then .redeems else .issues,c.ownerPays,c.trIn,c.trOut⟩

def Rated (v : StepPolicyFees.View) (c : Context) :=
  Bounded v ∧ c.trIn = base v c.book.input ∧ c.trOut = base v c.book.output

def Covers (r : Rules) (c : Context) (xs : List Next) (pool : Option Offer) :=
  ∀ o ∈ listed xs pool, ∃ w, o.checks = StepPolicyTransfer.checks r w c.book o.owner

variable {v : StepPolicyFees.View} {c : Context} {r : Rules} {m : Math}
  {s : State} {a : Call} {o : Offer} {xs : List Next} {pool : Option Offer}

theorem charges_eq (rated : Rated v c) (o : Offer) :
    charges c o = final v c.policy c.book c.redeems c.ownerPays o.owner o.key.isNone := by
  simp only [BookStep.charges,rated.2.1,rated.2.2]
  rfl

theorem charge_range {amm : Bool} {i g : Nat} (rated : Rated v c)
    (cost : charge (quote c) amm = some (i,g)) : Range i ∧ Range g := by
  unfold charge at cost
  split at cost
  · contradiction
  · have eq := Option.some.inj cost
    simp only [quote,rated.2.1,rated.2.2] at eq
    let redeem := ((if c.redeems then StepPolicyQuality.Debt.redeems else .issues) ==
      StepPolicyQuality.Debt.redeems)
    let pay := c.ownerPays && !amm && !c.policy.crossing
    have good := StepPolicyFees.quoted_range rated.1 c.policy c.book redeem pay
    change StepPolicyFees.quoted v c.policy c.book redeem pay = (i,g) at eq
    rw [eq] at good
    exact good

theorem safe_quotient {amm : Bool} {i g : Nat} (rated : Rated v c)
    (cost : charge (quote c) amm = some (i,g)) :
    (StepPolicyCompose.nudge i g).m < 2^63 ∧
    (StepPolicyCompose.nudge i g).e = -17 :=
  (StepPolicyCompose.quotient (charge_range rated cost).1 (charge_range rated cost).2).2

theorem rates (rated : Rated v c) (ok : BookStepGate.Eligible r c m s o a) :
    Range a.inRate ∧ Range a.outRate ∧ (a.key = none → a.outRate = StepPolicy.one) := by
  obtain ⟨key,ir,gr⟩ := (BookStepGate.authorized ok).2.2.2
  rw [ir,gr,charges_eq rated,key]
  obtain ⟨incoming,outgoing⟩ := StepPolicyFees.final_range rated.1 c.policy c.book
    c.redeems c.ownerPays o.owner o.key.isNone
  refine ⟨incoming,outgoing,?_⟩
  intro none
  simp [final,StepPolicy.rates,none]

theorem verified (rated : Rated v c) (cover : Covers r c xs pool)
    (hit : a ∈ (run r c m xs pool).calls) :
    Range a.inRate ∧ Range a.outRate ∧ (a.key = none → a.outRate = StepPolicy.one) ∧
    ∃ o ∈ listed xs pool, ∃ w, a.key = o.key ∧
      (run r c m xs pool).current = some o.quality ∧
      (if enabled r featureMPTokensV2.id then o.auth else o.cancelAuth) = 0 ∧
      o.checks = StepPolicyTransfer.checks r w c.book o.owner ∧
      StepPolicyTransfer.Allowed r w c.policy c.book o.owner ∧
      (c.policy.crossing = true → c.policy.defaultPath = true →
        o.quality ≤ c.policy.limit ∧ (o.owner ≠ c.policy.src ∨ o.owner ≠ c.policy.dst)) := by
  obtain ⟨x,mem,_,ok,eq⟩ := (BookStepTrace.run_source r c m xs pool).2 a hit
  obtain ⟨auth,dex,policy,key,_,_⟩ := BookStepGate.authorized ok
  obtain ⟨w,known⟩ := cover x mem
  obtain ⟨i,g,amm⟩ := rates rated ok
  rw [known] at dex
  exact ⟨i,g,amm,x,mem,w,key,eq,auth,known,StepPolicyTransfer.check_iff.mp dex,policy⟩

end XRPL.StepPolicyLink
