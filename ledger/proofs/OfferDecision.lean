import OfferFee
import OfferTick

/-! Application control around flowCross. Both the residual and arithmetic
    observations are inputs. The side flag identifies the selected sandbox. -/
namespace XRPL.OfferDecision
open OfferCreate (Amount Packet flag)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_2_0)

structure Cross where
  code : Int
  pays : Amount
  gets : Amount
  deriving Repr, DecidableEq

structure Facts where
  tick : OfferTick.Facts
  flow : Cross
  openLedger : Bool
  rate : Nat
  creator : Bool
  preFee : Int
  reserve : Int
  ownerPage : Option Nat
  primaryPage : Option Nat
  openPage : Option Nat
  residualRate : Nat
  deriving Repr, DecidableEq

structure Result where
  code : Int
  primary : Bool
  place : Bool
  deriving DecidableEq, Repr

def stop (code : Int) : Result := ⟨code,true,false⟩
def kill : Result := ⟨150,false,false⟩
def placed : Result := ⟨0,true,true⟩
def limited (crossed : Bool) := if crossed then stop 0 else kill

def version (r : Rules) := enabled r featureMPTokensV2.id
def initial (r : Rules) (x : Packet) (f : Facts) := OfferTick.apply x (version r) f.tick
def crossed (r : Rules) (x : Packet) (f : Facts) :=
  let amounts := initial r x f
  amounts.pays != f.flow.pays || amounts.gets != f.flow.gets

def blocked (r : Rules) (x : Packet) (f : Facts) :=
  OfferFee.blocked (version r) f.flow.pays.asset.token
    (initial r x f).quality f.flow.pays.mantissa f.rate

def openRate (r : Rules) (x : Packet) (f : Facts) :=
  if enabled r fixCleanup3_2_0.id then (initial r x f).quality else f.residualRate

def directories (x : Packet) (f : Facts) : Result :=
  if f.ownerPage.isNone then stop 121 else
  if f.primaryPage.isNone then stop 121 else
  if flag x 0x100000 then
    if x.domain.isNone then stop 144 else
    if f.openPage.isNone then stop 121 else placed
  else placed

def remainder (r : Rules) (x : Packet) (f : Facts) : Result :=
  if flag x 0x40000 then kill else
  if flag x 0x20000 then limited (crossed r x f) else
  if blocked r x f then limited (crossed r x f) else
  if !f.creator then ⟨-192,false,false⟩ else
  if f.preFee < f.reserve then stop (if crossed r x f then 0 else 123) else
  directories x f

def outcome (r : Rules) (x : Packet) (f : Facts) : Result :=
  if f.flow.code = 105 ∧ f.openLedger then stop (-395) else
  if f.flow.code ≠ 0 then stop f.flow.code else
  if f.flow.pays.negative || f.flow.gets.negative then stop (-192) else
  if f.flow.pays.mantissa = 0 ∨ f.flow.gets.mantissa = 0 then stop 0 else
  remainder r x f

def expired (x : Packet) (close : Nat) := x.expiration.any (fun n => decide (n ≤ close))

def apply (r : Rules) (x : Packet) (f : Facts) (close : Nat) (cancel : Int) : Result :=
  if expired x close then stop 148 else
  if cancel ≠ 0 then stop cancel else
  if (initial r x f).stopped then stop 0 else
  outcome r x f

def CanAdd (x : Packet) (f : Facts) :=
  f.ownerPage ≠ none ∧ f.primaryPage ≠ none ∧
  (flag x 0x100000 = true → x.domain ≠ none ∧ f.openPage ≠ none)

def Rest (r : Rules) (x : Packet) (f : Facts) :=
  flag x 0x40000 = false ∧ flag x 0x20000 = false ∧ blocked r x f = false ∧
  f.creator = true ∧ f.reserve ≤ f.preFee ∧ CanAdd x f

def Positive (f : Facts) :=
  f.flow.code = 0 ∧ f.flow.pays.positive = true ∧ f.flow.gets.positive = true

def Placement (r : Rules) (x : Packet) (f : Facts) (close : Nat) (cancel : Int) :=
  expired x close = false ∧ cancel = 0 ∧ (initial r x f).stopped = false ∧
  Positive f ∧ Rest r x f

variable {x : Packet} {f : Facts} {r : Rules} {close : Nat} {cancel : Int}

theorem directories_iff : (directories x f).place = true ↔ CanAdd x f := by
  cases h : flag x 0x100000 <;> simp [directories,CanAdd,h]
  all_goals (repeat' split) <;> simp_all [placed,stop]

theorem remainder_iff : (remainder r x f).place = true ↔ Rest r x f := by
  unfold remainder
  have never : (limited (crossed r x f)).place = false := by cases crossed r x f <;> rfl
  (repeat' split) <;> simp_all [kill,stop,Rest,Int.not_lt,directories_iff] <;> omega

theorem outcome_iff : (outcome r x f).place = true ↔ Positive f ∧ Rest r x f := by
  by_cases fail : f.flow.code ≠ 0
  · unfold outcome
    split
    · simp [Positive,fail,stop]
    · simp [Positive,fail,stop]
  have ok := Decidable.not_not.mp fail
  simp only [outcome,Positive,ok,show (0 : Int) ≠ 105 by decide,false_and,
    ne_eq,not_true_eq_false,if_false,true_and]
  by_cases neg : (f.flow.pays.negative || f.flow.gets.negative) = true
  · rw [if_pos neg]
    rcases Bool.or_eq_true_iff.mp neg with h | h <;> simp [h,stop,Amount.positive]
  rw [if_neg neg]
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at neg
  simp [Amount.positive,neg.1,neg.2]
  split
  · next bad => rcases bad with h|h <;> simp [stop,h]
  · next g => simp [remainder_iff,(not_or.mp g).1,(not_or.mp g).2]

theorem place_iff : (apply r x f close cancel).place = true ↔ Placement r x f close cancel := by
  unfold apply
  (repeat' split) <;> simp_all [stop,Placement,outcome_iff]

theorem remainder_result (h : Rest r x f) : remainder r x f = placed := by
  rcases h with ⟨a,b,c,d,e,g,l,m⟩
  have enough : ¬ f.preFee < f.reserve := Int.not_lt.mpr e
  by_cases hit : flag x 0x100000 = true
  · obtain ⟨k,n⟩ := m hit
    simp [remainder,a,b,c,d,enough,directories,g,l,hit,k,n]
  simp [remainder,a,b,c,d,enough,directories,g,l,hit]

theorem positive (h : Positive f) : outcome r x f = remainder r x f := by
  rcases h with ⟨code,p,g⟩
  simp [Amount.positive] at p g
  simp [outcome,code,p,g]

theorem placement (h : Placement r x f close cancel) : apply r x f close cancel = placed := by
  rcases h with ⟨a,b,c,d,e⟩
  simp [apply,a,b,c,positive d,remainder_result e]


end XRPL.OfferDecision
