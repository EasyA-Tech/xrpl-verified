import ApplyPaymentNative
import OracleReserve

/-! Reserve after account insertion. Account sponsorship concerns a different
    field and a different ledger count than a sponsor of the transaction fee. -/
namespace XRPL.ApplyPaymentReserve
open ApplyPayment
open ApplyPaymentNative (Funded)
open ApplyPaymentPrefix (sponsored)
open OracleReserve (Counts Fees accounts owners charge)
open Activation (Rules enabled)
open AmendmentTable (featureSponsor)
open CommonStages (Payer Sponsor getFeePayer)

def payerID : Payer → Nat
  | .account a | .delegate a | .preFunded a _ | .coSigned a => a

def payer (src : Nat) (delegate : Option Nat) (grant : Option Sponsor) :=
  match grant with
  | some g => if g.forFee then g.id else delegate.getD src
  | none => delegate.getD src

def counts (base : Counts) (a : Account) :=
  {base with hasSponsor := a.sponsor.isSome,sponsoringAccounts := a.sponsoring}

def next (s : Account) : Account := {s with sponsoring := s.sponsoring + 1}

def cost (r : Rules) (c : Counts) (fees : Fees) (s : Account) := charge r (counts c s) fees 0
abbrev fits (s : Account) := (if s.sponsor.isSome then 0 else 1) + s.sponsoring < Arithmetic.max32

def measured (r : Rules) (c : Counts) (fees : Fees) (x : Packet) (f : Facts) : Facts :=
  {f with
    reserve := ((prepare r x f).src.map (cost r c fees)).getD 0
    base := fees.base}

variable {r : Rules} {c : Counts} {fees : Fees} {s : Account} {x : Packet} {f : Facts}

theorem payer_eq (src : Nat) (delegate : Option Nat) (grant : Option Sponsor) :
    payerID (getFeePayer src delegate grant) = payer src delegate grant := by
  cases grant with
  | none => cases delegate <;> rfl
  | some g =>
    cases delegate <;> cases p : g.forFee <;> cases h : g.relation <;>
      simp [getFeePayer,payer,p,h,payerID]

theorem delegated {d : Nat} {grant : Option Sponsor} (other : d ≠ x.account)
    (no : ∀ g, grant = some g → g.forFee = false)
    (link : x.payer = payerID (getFeePayer x.account (some d) grant)) :
    minimum x f = f.reserve := by
  rw [payer_eq] at link
  cases grant with
  | none => simp [minimum,link,payer,other]
  | some g => simp [minimum,link,payer,no g rfl,other]

theorem covered {g : Sponsor} {d : Option Nat} (isFee : g.forFee = true)
    (other : g.id ≠ x.account) (link : x.payer = payerID (getFeePayer x.account d (some g))) :
    minimum x f = f.reserve := by
  rw [payer_eq] at link
  simp [minimum,link,payer,isFee,other]

theorem same (r : Rules) (x : Packet) (f : Facts) (c : Counts) (fees : Fees) :
    prepare r x (measured r c fees x f) = prepare r x f := rfl

theorem account_step (s : Account) (c : Counts) :
    accounts true (counts c (next s)) =
      accounts true (counts c s) + (if fits s then 1 else 0) := by
  by_cases h : fits s
  · rw [if_pos h]
    unfold fits at h
    simp only [accounts,counts,next,↓reduceIte]; omega
  rw [if_neg h]
  unfold fits at h
  simp only [accounts,counts,next,↓reduceIte]; omega

theorem object_step (s : Account) (c : Counts) (on : Bool) :
    owners on (counts c (next s)) 0 = owners on (counts c s) 0 := rfl

theorem increment (r : Rules) (s : Account) (c : Counts) (fees : Fees) :
    cost r c fees (next s) = cost r c fees s +
      (if enabled r featureSponsor.id && decide (fits s) then fees.base else 0) := by
  unfold cost charge OracleReserve.required
  rw [object_step]
  cases h : enabled r featureSponsor.id
  · simp [accounts]
  rw [account_step]
  by_cases yes : fits s
  · simp [yes,Arithmetic.reserve,Int.mul_add]
    omega
  simp [yes]

theorem checked (valid : (counts c s).Valid) (safe : fees.Safe) :
    OracleReserve.checked (enabled r featureSponsor.id) (counts c s) fees 0 =
      some (cost r c fees s) := OracleReserve.checked_exact valid safe _ _

theorem after_creation (pass : (clean r x f).1 = 0) (absent : f.dst = none)
    (flag : sponsor x = true) (src : f.src = some s) (room : s.sponsoring ≠ 2^32 - 1) :
    (measured r c fees x f).reserve = cost r c fees s +
      (if enabled r featureSponsor.id && decide (fits s) then fees.base else 0) := by
  rw [measured,sponsored pass absent flag src room]
  exact increment r s c fees

theorem threshold (pass : (clean r x f).1 = 0) (absent : f.dst = none)
    (flag : sponsor x = true) (src : f.src = some s) (room : s.sponsoring ≠ 2^32 - 1)
    (on : enabled r featureSponsor.id = true) (space : fits s) :
    Funded x (measured r c fees x f) ↔
      drops x + (cost r c fees s + fees.base) ≤ f.preFee ∧
      (x.payer = x.account → drops x + x.fee ≤ f.preFee) := by
  rw [ApplyPaymentNative.funded,after_creation pass absent flag src room]
  simp [on,space,measured]

theorem sponsored_dst (x : Packet) (f : Facts) (fees : Fees)
    (on : enabled r featureSponsor.id = true) :
    cost r {owner := 0} fees {sequence := f.sequence,sponsor := some x.account} = 0 := by
  have h : owners true (counts {owner := 0}
      {sequence := f.sequence,sponsor := some x.account}) 0 = 0 := rfl
  rw [cost,charge,on,OracleReserve.required,h]
  simp [accounts,counts,Arithmetic.reserve]

end XRPL.ApplyPaymentReserve
