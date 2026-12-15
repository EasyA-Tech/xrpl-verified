import MptEndpointCheck
import OfferAuth
import StepPolicyTransfer

/-! Legacy MPT authorization and transfer between two accounts. A legacy
    call requires the token but uses weak line checks for underlying IOUs. -/
namespace XRPL.MptEndpointPolicy
open MptEndpoint
open OfferCreate (Asset)
open Activation (Rules Active enabled enabled_iff)
open AmendmentTable (featureSingleAssetVault fixCleanup3_2_0 fixCleanup3_3_0)
open OfferAuth (exempt underlying holderCode)
open StepPolicyTransfer (View disabled)

def legacy (r : Rules) (v : OfferAuth.View) (owner : Nat) (fuel : Nat) : Asset → Int
  | .issue c i => OfferAuth.iou r v owner false c i
  | .mpt n i =>
    match v.issue n i with
    | none => 160
    | some a =>
      if i = owner then 0 else
      if enabled r fixCleanup3_3_0.id && exempt r v owner then 0 else
      let dependency :=
        if !enabled r featureSingleAssetVault.id then 0 else
        match fuel with
        | 0 => 144
        | k+1 =>
          match underlying v i with
          | none => -192
          | some none => 0
          | some (some b) => legacy r v owner k b
      CommonFlight.first [dependency,holderCode r v owner true a (v.holder n i owner)]

def line (v : View) (c i fromID toID : Nat) : Int :=
  if c = 0 ∨ i = fromID ∨ i = toID then 0 else
  match v.defaultRipple i with
  | none => -192
  | some b => if disabled v c i fromID b && disabled v c i toID b then -90 else 0

def transfer (r : Rules) (v : View) (fromID toID : Nat) (fuel : Nat) : Asset → Int
  | .issue c i => line v c i fromID toID
  | .mpt n i =>
    match v.trade.issuance n i with
    | none => 160
    | some a =>
      if fromID = i ∨ toID = i then 0 else
      if !v.can n i then 134 else
      if !enabled r fixCleanup3_2_0.id then 0 else
      match a.reference with
      | none => 0
      | some ref =>
        match fuel with
        | 0 => 144
        | k+1 =>
          match v.trade.holding ref with
          | none => -192
          | some h => transfer r v fromID toID k (OfferTrade.underlying i h)

def Through (r : Rules) (v : View) (a b fuel : Nat) : Asset → Prop
  | .issue c i => c = 0 ∨ i = a ∨ i = b ∨
      ∃ flag, v.defaultRipple i = some flag ∧
        (disabled v c i a flag = false ∨ disabled v c i b flag = false)
  | .mpt n i => ∃ t, v.trade.issuance n i = some t ∧
      (a = i ∨ b = i ∨ (v.can n i = true ∧
        (Active r fixCleanup3_2_0.id → ∀ ref, t.reference = some ref →
          match fuel with
          | 0 => False
          | k+1 => ∃ h, v.trade.holding ref = some h ∧
              Through r v a b k (OfferTrade.underlying i h))))

variable {r : Rules} {u : OfferAuth.View} {v : View} {a b i c n k : Nat}
    {x : Asset} {issue : OfferAuth.Issue}

theorem auth_absent (absent : u.issue n i = none) :
    legacy r u a k (.mpt n i) = 160 := by cases k <;> simp [legacy,absent]

theorem auth_iff (found : u.issue n i = some issue) :
    legacy r u a (k+1) (.mpt n i) = 0 ↔
      i = a ∨ (Active r fixCleanup3_3_0.id ∧ exempt r u a = true) ∨
      ((Active r featureSingleAssetVault.id →
        underlying u i = some none ∨
          ∃ asset, underlying u i = some (some asset) ∧ legacy r u a k asset = 0) ∧
        (∃ grant, u.holder n i a = some grant ∧
          ((∃ d, issue.domain = some d ∧ OfferAuth.domain u a d = 0) ∨
          (¬ Active r fixCleanup3_3_0.id ∧ exempt r u a = true) ∨
          issue.requires = false ∨ grant = true))) := by
  have token : holderCode r u a true issue (u.holder n i a) = 0 ↔
      ∃ grant, u.holder n i a = some grant ∧
          ((∃ d, issue.domain = some d ∧ OfferAuth.domain u a d = 0) ∨
          (¬ Active r fixCleanup3_3_0.id ∧ exempt r u a = true) ∨
          issue.requires = false ∨ grant = true) := by
    cases h : u.holder n i a <;> simp [OfferAuth.strong_missing,OfferAuth.explicit_ok]
  rw [← token,legacy]
  simp only [found,Bool.and_eq_true,enabled_iff]
  by_cases own : i = a
  · simp [own]
  rw [if_neg own,or_iff_right own]
  have early : (enabled r fixCleanup3_3_0.id && exempt r u a) = true ↔
      Active r fixCleanup3_3_0.id ∧ exempt r u a = true := by simp [enabled_iff]
  by_cases ex : Active r fixCleanup3_3_0.id ∧ exempt r u a = true
  · rw [if_pos (early.mpr ex)];exact iff_of_true rfl (.inl ex)
  rw [if_neg (mt early.mp ex),or_iff_right ex,CommonFlight.first_iff]
  cases on : enabled r featureSingleAssetVault.id <;> cases dep : underlying u i with
  | none => simp [on,dep,← enabled_iff]
  | some z => cases z <;> simp [on,dep,← enabled_iff]

theorem same : transfer r v a a k x = StepPolicyTransfer.canTransfer r v a k x := by
  induction k generalizing x with
  | zero =>
    cases x <;> simp [transfer,StepPolicyTransfer.canTransfer,line,StepPolicyTransfer.issue] <;> rfl
  | succ k ih =>
    cases x <;> simp [transfer,StepPolicyTransfer.canTransfer,line,StepPolicyTransfer.issue,ih] <;> rfl

theorem line_iff : line v c i a b = 0 ↔ c = 0 ∨ i = a ∨ i = b ∨
    ∃ flag, v.defaultRipple i = some flag ∧
      (disabled v c i a flag = false ∨ disabled v c i b flag = false) := by
  by_cases h : c = 0 ∨ i = a ∨ i = b
  · rcases h with h|h|h <;> simp [line,h]
  simp only [line,if_neg h]
  simp only [not_or] at h
  cases g : v.defaultRipple i with
  | none => simp [h]
  | some t =>
    cases ea : disabled v c i a t <;> cases eb : disabled v c i b t <;> simp [ea,eb,h]

theorem transfer_iff : transfer r v a b k x = 0 ↔ Through r v a b k x := by
  induction k generalizing x with
  | zero =>
    cases x with
    | issue => exact line_iff
    | mpt seq issuer =>
      cases h : v.trade.issuance seq issuer with
      | none => simp [transfer,Through,h]
      | some t =>
        by_cases own : a = issuer ∨ b = issuer
        · rcases own with p|p <;> simp [transfer,Through,h,p]
        simp only [not_or] at own
        cases tr : v.can seq issuer <;> cases ref : t.reference <;>
          cases fix : enabled r fixCleanup3_2_0.id <;>
          simp [transfer,Through,h,own,tr,ref,← enabled_iff,fix]
  | succ left ih =>
    cases x with
    | issue => exact line_iff
    | mpt seq issuer =>
      cases h : v.trade.issuance seq issuer with
      | none => simp [transfer,Through,h]
      | some t =>
        by_cases own : a = issuer ∨ b = issuer
        · rcases own with p|p <;> simp [transfer,Through,h,p]
        simp only [not_or] at own
        cases tr : v.can seq issuer <;> cases ref : t.reference <;>
          cases fix : enabled r fixCleanup3_2_0.id <;>
          simp [transfer,Through,h,own,tr,ref,← enabled_iff,fix]
        rename_i key
        cases got : v.trade.holding key <;> simp [got,ih]

end XRPL.MptEndpointPolicy
