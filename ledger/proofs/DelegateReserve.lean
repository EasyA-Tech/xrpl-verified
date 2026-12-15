import DelegateCases
import DelegateDispatch
import OracleReserve

/-! Concrete reserve calls for one new Delegate row on a typed account root. -/
namespace XRPL.DelegateReserve
open DelegateSet
open Activation (Rules enabled)
open AmendmentTable (featureSponsor)
open OracleReserve (Counts Fees required checked)
open CommonFlight (Tx)
open CommonStages (ite_eq_iff)

structure Account where
  balance : Int
  counts : Counts
  deriving DecidableEq, Repr

structure Budget where
  fees : Fees
  owner : Account
  ownerPseudo : Bool
  accounts : Nat → Option Account
  remaining : Nat → Option Nat

def requested (tx : Tx) : Option Nat :=
  if tx.sponsorFlags.getD 0 &&& 2 != 0 then tx.sponsor else none

/-- The owner root is the one obtained at the transaction's own account. -/
def effective (tx : Tx) (b : Budget) :=
  if b.ownerPseudo then none else requested tx

def stamp (tx : Tx) (b : Budget) :=
  (requested tx).filter (fun s => (b.accounts s).isSome)

def enough (a : Account) (fees : Fees) (on : Bool) : Int :=
  if a.balance < required on a.counts fees 1 then 141 else 0

def sponsorCode (tx : Tx) (b : Budget) (s : Nat) (a : Account) : Int :=
  match b.remaining s with
  | none => if tx.sponsorSig.isNone then 144 else enough a b.fees true
  | some n => if n < 1 then 141 else enough a b.fees true

def reserve (r : Rules) (tx : Tx) (b : Budget) : Int :=
  let on := enabled r featureSponsor.id
  match effective tx b with
  | none => enough b.owner b.fees on
  | some s =>
    match b.accounts s with
    | none => 144
    | some a => if on then sponsorCode tx b s a else enough b.owner b.fees false

def facts (r : Rules) (tx : Tx) (b : Budget) (f : Facts) : Facts :=
  {f with reserve := reserve r tx b, sponsor := stamp tx b}

def Allowed (sig : Bool) (remaining : Option Nat) : Prop :=
  match remaining with
  | none => sig = true
  | some n => 1 ≤ n

def Affordable (r : Rules) (tx : Tx) (b : Budget) : Prop :=
  match effective tx b with
  | none => required (enabled r featureSponsor.id) b.owner.counts b.fees 1 ≤ b.owner.balance
  | some s => ∃ a, b.accounts s = some a ∧
    Allowed tx.sponsorSig.isSome (b.remaining s) ∧
    required true a.counts b.fees 1 ≤ a.balance

variable {r : Rules} {tx : Tx} {b : Budget} {s : Nat} {a : Account} {x : Packet}
    {f : Facts} {q : GateDispatch.Request} {v : CommonFlight.Validity}

theorem enabled_when_requested (pass : DelegateDispatch.run r q v x = 0)
    (req : requested q.tx = some s) : enabled r featureSponsor.id = true := by
  have pre := (CommonFlight.preflight1_iff _ _).mp (DelegateDispatch.run_iff.mp pass).2.2.2.1
  have ok := pre.2.2.2.2.2.2.2.2.1
  have present : q.tx.sponsor = some s := by
    unfold requested at req
    split at req
    · exact req
    · contradiction
  simp [CommonFlight.SponsorOK,DelegateDispatch.common,DelegateDispatch.request,
    GateDispatch.context,present] at ok
  obtain ⟨_,_,active,_⟩ := ok
  exact active

theorem enough_iff {on : Bool} {fees : Fees} :
    enough a fees on = 0 ↔ required on a.counts fees 1 ≤ a.balance := by
  simp [enough,ite_eq_iff]

theorem exact_checked {on : Bool} {fees : Fees} (valid : a.counts.Valid) (safe : fees.Safe) :
    enough a fees on = 0 ↔ ∃ n, checked on a.counts fees 1 = some n ∧ n ≤ a.balance := by
  simp [enough_iff,OracleReserve.checked_exact valid safe]

theorem sponsored_iff : sponsorCode tx b s a = 0 ↔
    Allowed tx.sponsorSig.isSome (b.remaining s) ∧ required true a.counts b.fees 1 ≤ a.balance := by
  cases budget : b.remaining s <;> cases sig : tx.sponsorSig <;>
    simp [Allowed,sponsorCode,budget,sig,ite_eq_iff,enough_iff,Nat.not_lt] <;> omega

theorem reserve_iff (ready : ∀ id, requested tx = some id → enabled r featureSponsor.id = true) :
    reserve r tx b = 0 ↔ Affordable r tx b := by
  cases e : effective tx b with
  | none => simp [reserve,Affordable,e,enough_iff]
  | some id =>
    have req : requested tx = some id := by
      unfold effective at e
      split at e
      · contradiction
      · exact e
    cases root : b.accounts id <;>
      simp [reserve,Affordable,e,root,ready id req,sponsored_iff]

theorem create_iff (pass : DelegateDispatch.run r q v x = 0) :
    (DelegateDispatch.evaluate r q v x none (facts r q.tx b f)).code = 0 ↔
    f.ownerExists = true ∧ f.targetExists = true ∧ f.pseudo = false ∧
    x.permissions ≠ [] ∧ Affordable r q.tx b ∧ f.ownerPage ≠ none ∧ f.destinationPage ≠ none := by
  have enough : reserve r q.tx b = 0 ↔ Affordable r q.tx b :=
    reserve_iff (fun _ => enabled_when_requested pass)
  simp [DelegateDispatch.evaluate,pass,DelegateCases.success,
    (DelegateDispatch.run_iff.mp pass).2.1,facts,enough]

theorem no_sponsor_capacity (empty : b.remaining s = some 0) :
    sponsorCode tx b s a = 141 := by
  simp [sponsorCode,empty]

theorem equality_boundary (a : Account) (fees : Fees) (on : Bool) :
    enough {a with balance := required on a.counts fees 1} fees on = 0 ∧
    enough {a with balance := required on a.counts fees 1 - 1} fees on = 141 := by
  simp [enough]
  omega


end XRPL.DelegateReserve
