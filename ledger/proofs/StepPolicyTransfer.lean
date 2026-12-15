import StepPolicyCheck

/-! Transfer permission as used by checkMPTDEX. The two transfer
    endpoints here are the same offer owner. Underlying vault holdings
    are followed through the same lookup as the trade projection. -/
namespace XRPL.StepPolicyTransfer
open StepPolicy (Policy Book Checks checkMPTDEX)
open StepPolicyCheck (Line)
open OfferCreate (Asset)
open Activation (Rules Active enabled enabled_iff)
open AmendmentTable (fixCleanup3_2_0)

structure View where
  trade : OfferTrade.View
  can : Nat → Nat → Bool
  defaultRipple : Nat → Option Bool
  line : Nat → Nat → Nat → Option Line

def disabled (v : View) (c issuer owner : Nat) (ripple : Bool) : Bool :=
  match v.line c issuer owner with
  | none => !ripple
  | some l => if owner < issuer then l.high else l.low

def issue (v : View) (c issuer owner : Nat) : Int :=
  if c = 0 ∨ issuer = owner then 0 else
  match v.defaultRipple issuer with
  | none => -192
  | some flag => if disabled v c issuer owner flag then -90 else 0

def canTransfer (r : Rules) (v : View) (owner : Nat) (fuel : Nat) : Asset → Int
  | .issue c issuer => issue v c issuer owner
  | .mpt n issuer =>
    match v.trade.issuance n issuer with
    | none => 160
    | some a =>
      if owner = issuer then 0 else
      if !v.can n issuer then 134 else
      if !enabled r fixCleanup3_2_0.id then 0 else
      match a.reference with
      | none => 0
      | some ref =>
        match fuel with
        | 0 => 144
        | left+1 =>
          match v.trade.holding ref with
          | none => -192
          | some h => canTransfer r v owner left (OfferTrade.underlying issuer h)

def Open (r : Rules) (v : View) (owner : Nat) (fuel : Nat) : Asset → Prop
  | .issue c i => c = 0 ∨ i = owner ∨
      ∃ flag, v.defaultRipple i = some flag ∧ disabled v c i owner flag = false
  | .mpt n i => ∃ a, v.trade.issuance n i = some a ∧
      (owner = i ∨ (v.can n i = true ∧
        (Active r fixCleanup3_2_0.id → ∀ ref, a.reference = some ref →
          match fuel with
          | 0 => False
          | left+1 => ∃ h, v.trade.holding ref = some h ∧ Open r v owner left (OfferTrade.underlying i h))))

def checks (r : Rules) (v : View) (b : Book) (owner : Nat) : Checks :=
  ⟨OfferTrade.trade r v.trade 5 b.input,OfferTrade.trade r v.trade 5 b.output,
   canTransfer r v owner 5 b.input,canTransfer r v owner 5 b.output⟩

def Allowed (r : Rules) (v : View) (p : Policy) (b : Book) (owner : Nat) :=
  OfferTrade.Allowed r v.trade 5 b.input ∧ OfferTrade.Allowed r v.trade 5 b.output ∧
    (b.input.token = true → b.previous = true → b.input.issuer ≠ owner →
      p.prevBook = false → Open r v owner 5 b.input) ∧
    (b.output.token = true → ¬(b.deliver.same b.output = true ∧ p.dst = b.output.issuer) →
      b.output.issuer ≠ owner → Open r v owner 5 b.output)

variable {v : View} {r : Rules} {p : Policy} {b : Book} {a : Asset} {owner n c i fuel : Nat}

theorem issue_iff : issue v c i owner = 0 ↔ c = 0 ∨ i = owner ∨
    ∃ flag, v.defaultRipple i = some flag ∧ disabled v c i owner flag = false := by
  by_cases z : c = 0 <;> by_cases e : i = owner <;> cases h : v.defaultRipple i <;>
    simp [issue,z,e,h]

theorem transfer_iff : canTransfer r v owner fuel a = 0 ↔ Open r v owner fuel a := by
  induction fuel generalizing a with
  | zero =>
    cases a with
    | issue => exact issue_iff
    | mpt seq issuer =>
      cases h : v.trade.issuance seq issuer with
      | none => simp [canTransfer,Open,h]
      | some t =>
        by_cases own : owner = issuer
        · simp [canTransfer,Open,h,own]
        cases tr : v.can seq issuer <;> cases ref : t.reference <;>
          cases fix : enabled r fixCleanup3_2_0.id <;>
          simp [canTransfer,Open,h,own,tr,ref,← enabled_iff,fix]
  | succ left ih =>
    cases a with
    | issue => exact issue_iff
    | mpt seq issuer =>
      cases h : v.trade.issuance seq issuer with
      | none => simp [canTransfer,Open,h]
      | some t =>
        by_cases own : owner = issuer
        · simp [canTransfer,Open,h,own]
        cases tr : v.can seq issuer <;> cases ref : t.reference <;>
          cases fix : enabled r fixCleanup3_2_0.id <;>
          simp [canTransfer,Open,h,own,tr,ref,← enabled_iff,fix]
        rename_i key
        cases got : v.trade.holding key <;> simp [got,ih]

theorem check_iff :
    checkMPTDEX p b owner (checks r v b owner) = true ↔ Allowed r v p b owner := by
  rw [StepPolicy.trade_iff]
  simp only [checks,OfferTrade.trade_iff,transfer_iff,Allowed]
  have imp (a b : Prop) : (a → b) ↔ ¬ a ∨ b := by
    by_cases h : a <;> simp [h]
  simp only [imp,Ne,Classical.not_not,Bool.not_eq_true,Bool.not_eq_false]

theorem no_input_check (notToken : b.input.token = false) (c : Checks) (x : Int) :
    checkMPTDEX p b owner {c with transferIn := x} = checkMPTDEX p b owner c := by
  simp [checkMPTDEX,notToken]

theorem no_output_check (delivered : b.deliver.same b.output = true)
    (dst : p.dst = b.output.issuer) (c : Checks) (x : Int) :
    checkMPTDEX p b owner {c with transferOut := x} = checkMPTDEX p b owner c := by
  simp [checkMPTDEX,delivered,dst]

end XRPL.StepPolicyTransfer
