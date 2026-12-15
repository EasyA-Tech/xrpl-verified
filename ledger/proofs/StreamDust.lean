import StreamFilter
import OfferRate

/-! Conditions for the extra quality test and the downward output limit.
    Conversion and multiplication results are observed at the STAmount boundary. -/
namespace XRPL.StreamDust
open Stream
open StreamFilter (Funded)
open OfferCreate (Asset Amount)
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_5_0)
variable {r : Rules} {b : Book} {e : Entry} {q : Nat} {a g : Amount}

def Tiny (q : Nat) (e : Entry) (pair : Amount × Amount) :=
  pair.1.positive = false ∨ pair.2.positive = false ∨
    (units pair.1 ≤ least e.pays.asset ∧ q < e.effectiveQuality)

theorem test_iff : test e = true ↔ integral e.pays.asset = true ∨
    (integral e.gets.asset = false ∧ units e.pays < units e.gets) := by
  simp [test]

theorem skip (lhs : integral e.pays.asset = false)
    (rhs : integral e.gets.asset = true ∨ units e.gets ≤ units e.pays) :
    dust q e = some false := by
  have no : ¬ test e = true := by
    rw [test_iff]
    rcases rhs with k|k <;> simp [lhs,k,Int.not_lt.mpr]
  rw [dust,if_neg no]

theorem clip_iff : clip e = true ↔
    (e.owner ≠ e.gets.asset.issuer ∨ e.gets.asset.token = true) ∧
      units (funds e false) < units e.gets := by
  cases h : e.gets.asset.token <;> simp [clip,unlimited,h]

theorem small_iff : small q e (a,g) = true ↔ Tiny q e (a,g) := by
  simp [small,Tiny,or_assoc]

theorem rejects : dust q e = some true ↔
    test e = true ∧ ∃ pair, effective e = some pair ∧ Tiny q e pair := by
  cases h : effective e with
  | none => by_cases on : test e = true <;> simp [dust,h,on]
  | some pair =>
    rcases pair with ⟨a,g⟩
    by_cases on : test e = true <;> simp [dust,h,on,small_iff]

theorem overflow : dust q e = none ↔ test e = true ∧ clip e = true ∧ e.clipped = none := by
  cases h : test e <;> cases c : clip e <;> simp [dust,h,effective,c]

theorem accepted : dust q e = some false ↔
    test e = false ∨ ∃ pair, effective e = some pair ∧ ¬ Tiny q e pair := by
  cases on : test e with
  | false => simp [dust,on]
  | true =>
    cases h : effective e with
    | none => simp [dust,on,h]
    | some pair =>
      rcases pair with ⟨a,g⟩
      simp [dust,on,h,← small_iff]

theorem minimum_only (testOn : test e = true) (ok : effective e = some (a,g))
    (pay : a.positive = true) (get : g.positive = true) :
    dust q e = some true ↔ units a ≤ least e.pays.asset ∧ q < e.effectiveQuality := by
  rw [rejects]
  simp [testOn,ok,Tiny,pay,get]

theorem no_only_out (lhs : integral e.pays.asset = false)
    (rhs : integral e.gets.asset = true) :
    dust q e = some false := skip lhs (.inl rhs)

theorem issuer_iou (iou : integral e.gets.asset = false) (own : e.owner = e.gets.asset.issuer) :
    funds e true = e.gets ∧ funds e false = e.gets ∧ unchanged e = true ∧ clip e = false := by
  simp [funds,iou,own,unchanged,clip]

theorem issuer_mpt (mpt : e.gets.asset.token = true) :
    funds e true = e.cancelFunds ∧ funds e false = e.funds ∧
      (clip e = true ↔ units e.funds < units e.gets) := by
  simp [funds,clip,unlimited,integral,mpt]

inductive Product
  | amount (v : Amount)
  | overflow
  | rangeError
  deriving DecidableEq, Repr

def reduce (r : Rules) (e : Entry) (p : Product) : Option (Option (Amount × Amount)) :=
  match p with
  | .overflow => some none
  | .rangeError =>
    if e.pays.asset.native && enabled r fixCleanup3_5_0.id then
      some (some (e.pays,funds e false))
    else none
  | .amount a =>
    let input := if units a > units e.pays then e.pays else a
    some (some (input,funds e false))

theorem limited (h : reduce r e (.amount a) = some (some (g,e.funds))) :
    units g = min (units a) (units e.pays) := by
  simp [reduce] at h
  split at h <;> rw [← h.1] <;> omega

theorem fallback :
    reduce r e .rangeError = some (some (e.pays,funds e false)) ↔
      e.pays.asset.native = true ∧ enabled r fixCleanup3_5_0.id = true := by
  simp [reduce]

theorem adjusted_price (env : OfferRate.Arithmetic)
    (eq : e.effectiveQuality = OfferRate.rate env g a) (testOn : test e = true)
    (ok : effective e = some (a,g)) (pay : a.positive = true) (get : g.positive = true)
    {v : OfferRate.Raw} (h : env.quotient a g = some v) (normal : OfferRate.Normal v) :
    dust q e = some true ↔ units a ≤ least e.pays.asset ∧ q < OfferRate.encode v := by
  have nz : g.mantissa ≠ 0 := by simp [Amount.positive] at get;exact get.2
  have digits : v.m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) normal.1)
  rw [minimum_only testOn ok pay get,eq]
  simp [OfferRate.rate,OfferRate.getRate,h,nz,digits]

end XRPL.StreamDust
