import InvariantTerms
import Accounting

/-! Interpret the generated adapter formulas on every typed native-value journal.
    Changes have a mandatory terminal entry, including erasures. -/
namespace XRPL.InvariantWords
open Accounting (Entry Change cap debit credit clean balancesOK accountOK bounded)
open InvariantTerms

abbrev W := BitVec 64
abbrev Acc := BitVec 128
def word (v : Int) : W := BitVec.ofInt 64 v
def wide (v : Int) : Acc := BitVec.ofInt 128 v
def fits (v : Int) := -(2^63) ≤ v ∧ v < 2^63

structure Row where
  tag : BitVec 16
  selected : Bool
  amount : W
  balance : W

def row : Entry → Row
  | .account n => ⟨97,true,0,word n⟩
  | .channel n p => ⟨120,true,word n,word p⟩
  | .escrow v => ⟨117,v.isSome,word (v.getD 0),0⟩
  | .sponsorship v => ⟨144,v.isSome,word (v.getD 0),0⟩
  | .other => ⟨0,false,0,0⟩

def before (c : Change) := row (c.before.getD .other)
def after (c : Change) := row c.after

def observe (c : Change) (a : Acc) : Acc :=
  let l := before c
  let r := after c
  inv_high a c.before.isNone l.tag l.selected l.amount l.balance
      c.deleted r.tag r.selected r.amount r.balance ++
    inv_low a c.before.isNone l.tag l.selected l.amount l.balance
      c.deleted r.tag r.selected r.amount r.balance

def check (c : Change) (bad : Bool) : Bool :=
  let l := before c
  let r := after c
  inv_balances bad c.before.isNone l.tag l.selected l.balance
    r.tag r.selected r.balance == 1

def value (r : Row) :=
  if r.tag == 97 then r.balance else if r.tag == 120 then r.amount - r.balance
  else if (r.tag == 117 || r.tag == 144) && r.selected then r.amount else 0

def take (c : Change) : W := if c.before.isNone then 0 else value (before c)
def give (c : Change) : W :=
  if c.deleted && (after c).tag != 97 then 0 else value (after c)

variable {v n a f : Int} {c : Change}

theorem exact_word (h : fits n) : (word n).toInt = n :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

theorem exact_wide (h : Accounting.inRange128 n) : (wide n).toInt = n :=
  BitVec.toInt_ofInt_eq_self (by decide) (by unfold Accounting.inRange128 at h; omega)
    (by unfold Accounting.inRange128 at h; omega)

theorem extend (h : fits n) : (word n).signExtend 128 = wide n := by
  rw [← BitVec.ofInt_toInt (x := (word n).signExtend 128),
    BitVec.toInt_signExtend_of_le (by decide),exact_word h]
  rfl

theorem difference (a b : Int) : word a - word b = word (a-b) := by
  unfold word
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,← BitVec.sub_neg,BitVec.neg_neg]

theorem amount (e : Entry) : value (row e) = word (Accounting.held e) := by
  cases e with
  | account => rfl
  | channel => exact difference _ _
  | escrow v => cases v <;> rfl
  | sponsorship v => cases v <;> rfl
  | other => rfl

theorem old_word (c : Change) : take c = word (debit c) := by
  cases c with
  | mk b a d =>
    cases b with
    | none => rfl
    | some v => exact amount v

theorem new_word (c : Change) : give c = word (credit c) := by
  cases c with
  | mk b a d =>
    cases d with
    | false =>
      have eq := amount a
      cases a <;> exact eq
    | true => cases a <;> rfl

theorem limits (h : bounded c) : fits (debit c) ∧ fits (credit c) := by
  unfold bounded cap at h
  unfold fits
  omega

theorem observe_eq (c : Change) (prior : Acc) :
    observe c prior = prior - (take c).signExtend 128 + (give c).signExtend 128 := by
  exact parts ..

theorem step (h : bounded c) (a : Int) :
    observe c (wide a) = wide (a - debit c + credit c) := by
  rw [observe_eq,old_word,new_word,extend (limits h).1,extend (limits h).2]
  unfold wide
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_add,BitVec.ofInt_neg,
      ← BitVec.sub_neg (y := -BitVec.ofInt 128 (debit c)),BitVec.neg_neg]

theorem fee (hf : fits f) (ha : fits a) :
    inv_fee (word f) (word a) = 1 ↔ 0 ≤ f ∧ f < cap ∧ f ≤ a := by
  have initial : (100000000000000000#64).toInt = cap := by decide
  simp [inv_fee,BitVec.sle_iff_toInt_le,BitVec.slt_iff_toInt_lt,
    exact_word hf,exact_word ha,initial,and_assoc]

theorem net (hv : Accounting.inRange128 v) (hf : fits f) :
    inv_net (wide v) (word f) = 1 ↔ v ≤ 0 ∧ -v = f := by
  have neg : (-wide v).toInt = -v := by
    rw [wide,← BitVec.ofInt_neg]
    apply exact_wide
    unfold Accounting.inRange128 at *
    omega
  have agree : -wide v = (word f).signExtend 128 ↔ -v = f := by
    rw [← BitVec.toInt_inj,neg,BitVec.toInt_signExtend_of_le (by decide),exact_word hf]
  simp [inv_net,BitVec.sle_iff_toInt_le,exact_wide hv,agree]

def ok (r : Row) : Bool := (r.tag != 97) ||
  (r.selected && (0#64).sle r.balance && r.balance.sle 100000000000000000#64)

theorem account_ok (h : fits n) : ok (row (.account n)) = accountOK (.account n) := by
  have initial : (100000000000000000#64).toInt = cap := by decide
  apply Bool.eq_iff_iff.mpr
  simp [ok,row,accountOK,BitVec.sle_iff_toInt_le,exact_word h,initial]

theorem old_ok (h : fits (debit c)) :
    (c.before.isNone || ok (before c)) = (c.before.map accountOK).getD true := by
  cases c with
  | mk b a d =>
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | account n => exact account_ok (n := n) h
      | _ => rfl

theorem new_ok (h : fits (credit c)) : ok (after c) = accountOK c.after := by
  cases c with
  | mk b a d =>
    cases a with
    | account n => exact account_ok (n := n) h
    | _ => rfl

theorem account_test (h : bounded c) (bad : Bool) :
    check c bad = (!bad && balancesOK c) := by
  change _ = (!bad && ((c.before.map accountOK).getD true && accountOK c.after))
  rw [← old_ok (limits h).1,← new_ok (limits h).2]
  apply Bool.eq_iff_iff.mpr
  simp [check,inv_balances,ok,and_assoc,or_assoc]
  intro _ _
  by_cases ht : (after c).tag = 97#16 <;> simp [ht]

theorem non_native (b c : W) (u : BitVec 16) (y : Bool) :
    inv_balances false false 97 false b u y c = 0 ∧
      inv_balances false true u y b 97 false c = 0 := by
  simp [inv_balances]

end XRPL.InvariantWords
