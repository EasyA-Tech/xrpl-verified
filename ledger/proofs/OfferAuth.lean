import OfferAccept
import OfferDomain
import OfferTrade

/-! Weak and strong requireAuth with bounded vault recursion and the release
    order of pseudo-account, holder and domain checks. -/
namespace XRPL.OfferAuth
open OfferCreate
open Activation (Rules Active enabled enabled_iff)
open AmendmentTable (featureSingleAssetVault featureMPTokensV2 fixCleanup3_3_0 fixCleanup3_4_0)
open CommonFlight (first first_cons)
open CommonStages (ite_eq_iff)

structure Account where
  pseudo : Bool := false
  vault : Option Nat := none
  requireAuth : Bool := false

structure Line where
  low : Bool
  high : Bool

structure Issue where
  requires : Bool
  domain : Option Nat

structure View where
  account : Nat → Option Account
  line : Nat → Nat → Nat → Option Line
  issue : Nat → Nat → Option Issue
  holder : Nat → Nat → Nat → Option Bool
  vault : Nat → Option Asset
  credentials : CredAccess.State
  close : Nat

def pseudo (v : View) (owner : Nat) := (v.account owner).any Account.pseudo

def exempt (r : Rules) (v : View) (owner : Nat) :=
  (enabled r featureSingleAssetVault.id || enabled r featureMPTokensV2.id) && pseudo v owner

def iou (r : Rules) (v : View) (owner : Nat) (strong : Bool) (currency issuer : Nat) : Int :=
  if currency = 0 ∨ issuer = owner then 0 else
  let required := (v.account issuer).any Account.requireAuth
  match v.line owner issuer currency with
  | none => if strong || required then 135 else 0
  | some t =>
    if !required then 0 else
    if (if owner > issuer then t.low else t.high) then 0 else
    if enabled r fixCleanup3_4_0.id && pseudo v owner then 0 else 134

def domain (v : View) (owner : Nat) (d : Nat) :=
  DomainAdmission.domainCode (CredAccess.view v.credentials v.close d) owner

def holderCode (r : Rules) (v : View) (owner : Nat) (strong : Bool)
    (a : Issue) (token : Option Bool) : Int :=
  if token.isNone && strong then 134 else
  let explicit :=
    if !enabled r fixCleanup3_3_0.id && exempt r v owner then 0 else
    if a.requires && !(token.getD false) then 134 else 0
  match a.domain with
  | none => explicit
  | some d =>
    let code := domain v owner d
    if code = 0 ∨ token = none then code else explicit

def underlying (v : View) (issuer : Nat) : Option (Option Asset) := do
  let a ← v.account issuer
  match a.vault with
  | none => some none
  | some d => (v.vault d).map some

def require (r : Rules) (v : View) (owner : Nat) (strong : Bool) (fuel : Nat)
    (asset : Asset) : Int :=
  match asset with
  | .issue currency issuer => iou r v owner strong currency issuer
  | .mpt seq issuer =>
    match v.issue seq issuer with
    | none => 160
    | some a =>
      if issuer = owner then 0 else
      if enabled r fixCleanup3_3_0.id && exempt r v owner then 0 else
      let dependency :=
        if !enabled r featureSingleAssetVault.id then 0 else
        match fuel with
        | 0 => 144
        | n+1 =>
          match underlying v issuer with
          | none => -192
          | some none => 0
          | some (some u) => require r v owner strong n u
      first [dependency,holderCode r v owner strong a (v.holder seq issuer owner)]

variable {r : Rules} {v : View} {owner issuer c seq k : Nat} {strong : Bool}
    {a : Issue} {t : Option Bool} {d : Nat} {asset : Asset}

theorem iou_iff (other : issuer ≠ owner) (custom : c ≠ 0) :
    iou r v owner strong c issuer = 0 ↔
      (strong = true → v.line owner issuer c ≠ none) ∧
      ((v.account issuer).any Account.requireAuth = true →
        ∃ l, v.line owner issuer c = some l ∧
          ((if owner > issuer then l.low else l.high) = true ∨
           Active r fixCleanup3_4_0.id ∧ pseudo v owner = true)) := by
  cases h : v.line owner issuer c with
  | none => simp [iou,h,other,custom,ite_eq_iff]
  | some l =>
    cases required : (v.account issuer).any Account.requireAuth <;>
      cases auth : (if owner > issuer then l.low else l.high) <;>
      by_cases hi : issuer < owner <;> simp [iou,other,custom,h,required,hi,enabled_iff] at auth ⊢ <;> simp [auth]

theorem strong_missing : holderCode r v owner true a none = 134 := by
  simp [holderCode]

theorem weak_domain (assigned : a.domain = some d) :
    holderCode r v owner false a none = domain v owner d := by
  simp [holderCode,assigned]

theorem domain_ok (assigned : a.domain = some d) (ok : domain v owner d = 0)
    (token : strong = true → t ≠ none) : holderCode r v owner strong a t = 0 := by
  cases t <;> cases strong <;> simp_all [holderCode]

theorem explicit_ok {auth : Bool} :
    holderCode r v owner strong a (some auth) = 0 ↔
      (∃ id, a.domain = some id ∧ domain v owner id = 0) ∨
      (¬Active r fixCleanup3_3_0.id ∧ exempt r v owner = true) ∨
      a.requires = false ∨ auth = true := by
  cases h : a.domain with
  | none =>
    cases on : enabled r fixCleanup3_3_0.id <;> cases ex : exempt r v owner <;> cases need : a.requires <;>
      simp [holderCode,h,← enabled_iff,on,ex,need,ite_eq_iff]
  | some id =>
    by_cases good : domain v owner id = 0 <;>
      cases on : enabled r fixCleanup3_3_0.id <;> cases ex : exempt r v owner <;> cases need : a.requires <;>
      simp [holderCode,h,← enabled_iff,on,ex,need,good,ite_eq_iff]

theorem missing (absent : v.issue seq issuer = none) :
    require r v owner strong k (.mpt seq issuer) = 160 := by
  cases k <;> rw [require] <;>
    simp [absent]

theorem self (found : v.issue seq issuer = some a) :
    require r v issuer strong k (.mpt seq issuer) = 0 := by
  cases k <;> rw [require] <;>
    simp [found]

theorem early (found : v.issue seq issuer = some a) (on : Active r fixCleanup3_3_0.id)
    (yes : exempt r v owner = true) :
    require r v owner strong k (.mpt seq issuer) = 0 := by
  cases k <;> rw [require] <;>
    simp [found,enabled_iff.mpr on,yes]

theorem inherited (found : v.issue seq issuer = some a) (other : issuer ≠ owner)
    (notEarly : ¬ (Active r fixCleanup3_3_0.id ∧ exempt r v owner = true))
    (on : Active r featureSingleAssetVault.id) (below : underlying v issuer = some (some asset)) :
    require r v owner strong (k+1) (.mpt seq issuer) = 0 ↔
    require r v owner strong k asset = 0 ∧
      holderCode r v owner strong a (v.holder seq issuer owner) = 0 := by
  rw [require]
  simp [found,other,below,CommonFlight.first_iff,enabled_iff.mpr on,enabled_iff,notEarly]

def facts (r : Rules) (v : View) (x : Packet) (f : Facts) : Facts :=
  {f with accept := {f.accept with mptAuth := require r v x.account false 5 x.pays.asset}}

def poolAsset (r : Rules) (v : View) (owner : Nat) (asset : Asset) : OfferAccept.PoolAsset :=
  ⟨asset,(v.account asset.issuer).isSome,require r v owner false 5 asset⟩

theorem weak_pool {p : Asset} :
    OfferAccept.Allowed (poolAsset r v owner p) ↔
    (p.native = false → p.token = false → (v.account p.issuer).isSome = true) ∧
    require r v owner false 5 p = 0 := Iff.rfl

theorem weak_accept {x : Packet} {f : Facts}
    (custom : x.pays.asset = .mpt seq issuer) (other : issuer ≠ x.account)
    (ok : claim r x (facts r v x f) = 0) :
    require r v x.account false 5 (.mpt seq issuer) = 0 ∧ f.accept.mptFrozen = 0 := by
  obtain ⟨_,_,_,_,_,_,_,allowed,_⟩ := OfferAdmission.claim_iff.mp ok
  rw [custom] at allowed
  have token := (OfferAccept.mpt_iff.mp (allowed rfl)).2 other
  simpa [facts,custom] using token

theorem weak_holder {x : Packet} {f : Facts}
    (custom : x.pays.asset = .mpt seq issuer) (other : issuer ≠ x.account)
    (ok : claim r x (facts r v x f) = 0) :
    ∃ p, v.issue seq issuer = some p := by
  cases h : v.issue seq issuer with
  | none =>
    have denied := (weak_accept custom other ok).1
    rw [missing h] at denied
    contradiction
  | some p => exact ⟨p,rfl⟩


end XRPL.OfferAuth
