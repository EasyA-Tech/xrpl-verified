import OfferAuth

/-! Funding predicates with the issuer exceptions, trust-line orientation,
    holder authorization and opaque view balance hooks. -/
namespace XRPL.OfferFunds
open OfferCreate
open Activation (Rules Active enabled enabled_iff)
open AmendmentTable (fixFrozenLPTokenTransfer featureSingleAssetVault
  featureConfidentialTransfer featureMPTokensV2)

structure Funds where
  auth : OfferAuth.View
  liquid : Int
  lineBalance : Option Int
  frozen : Bool
  deep : Bool
  amm : Bool
  poolFound : Bool
  poolFrozen : Bool
  transfer : Int
  tokenAmount : Nat
  iouHook : Int → Int
  tokenHook : Nat → Int

def usable (r : Rules) (u : Funds) (issuer : Nat) : Bool :=
  !u.frozen && !u.deep &&
    (!enabled r fixFrozenLPTokenTransfer.id ||
      ((u.auth.account issuer).isSome && (!u.amm || (u.poolFound && !u.poolFrozen)))) &&
    u.transfer == 0

def line (r : Rules) (u : Funds) (owner issuer : Nat) : Int :=
  let raw := if usable r u issuer then u.lineBalance.getD 0 else 0
  u.iouHook (if owner > issuer then -raw else raw)

def strong (r : Rules) :=
  enabled r featureSingleAssetVault.id || enabled r featureConfidentialTransfer.id

def authorized (r : Rules) (u : Funds) (owner seq issuer : Nat) (grant : Bool) : Bool :=
  if strong r then OfferAuth.require r u.auth owner true 5 (.mpt seq issuer) == 0
  else !(u.auth.issue seq issuer).any OfferAuth.Issue.requires || grant

def available (r : Rules) (u : Funds) (owner seq issuer : Nat) : Nat :=
  match u.auth.holder seq issuer owner with
  | none => 0
  | some grant =>
    if u.frozen || !authorized r u owner seq issuer grant then 0 else u.tokenAmount

def token (r : Rules) (u : Funds) (owner seq issuer : Nat) : Int :=
  let amount := available r u owner seq issuer
  if enabled r featureMPTokensV2.id then u.tokenHook amount else Int.ofNat amount

/-- The MPT issuer exception is checked before accountFunds, bypassing it.
    For the IOU issuer, accountFunds returns the offered amount itself. -/
def passes (r : Rules) (u : Funds) (x : Packet) : Bool :=
  match x.gets.asset with
  | .issue 0 _ => decide (0 < u.liquid)
  | .issue _ issuer =>
    if issuer = x.account then x.gets.positive else decide (0 < line r u x.account issuer)
  | .mpt seq issuer => issuer == x.account || decide (0 < token r u x.account seq issuer)

def facts (r : Rules) (u : Funds) (x : Packet) (f : Facts) : Facts :=
  {f with funded := passes r u x}

variable {r : Rules} {x : Packet} {u : Funds} {f : Facts}
    {owner issuer seq c : Nat}

theorem funding (ok : claim r x (facts r u x f) = 0) : passes r u x = true := by
  cases h : passes r u x with
  | true => rfl
  | false =>
    obtain ⟨n,eq⟩ := OfferAdmission.funded ok h
    simp [passes,eq] at h

theorem native (kind : x.gets.asset = .issue 0 issuer) :
    passes r u x = true ↔ 0 < u.liquid := by simp [passes,kind]

theorem issuer_iou (valid : flight r x = 0) (kind : x.gets.asset = .issue c x.account)
    (custom : c ≠ 0) : passes r u x = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,positive,_⟩ := OfferAdmission.flight_iff.mp valid
  cases c <;> simp_all [passes]

theorem issuer_mpt (kind : x.gets.asset = .mpt seq x.account) :
    passes r u x = true := by simp [passes,kind]

theorem line_iff (plain : ∀ n, u.iouHook n = n) :
    0 < line r u owner issuer ↔ usable r u issuer = true ∧
      ∃ n, u.lineBalance = some n ∧ (if issuer < owner then n < 0 else 0 < n) := by
  cases valid : usable r u issuer <;> cases bal : u.lineBalance <;>
    by_cases hi : issuer < owner <;> simp [line,plain,valid,bal,hi]

theorem usable_iff : usable r u issuer = true ↔
    u.frozen = false ∧ u.deep = false ∧
    (Active r fixFrozenLPTokenTransfer.id → (u.auth.account issuer).isSome = true ∧
      (u.amm = true → u.poolFound = true ∧ u.poolFrozen = false)) ∧ u.transfer = 0 := by
  cases on : enabled r fixFrozenLPTokenTransfer.id <;> cases a : u.amm <;>
    simp [usable,← enabled_iff,on,a,and_assoc]

theorem token_iff (plain : ∀ n, u.tokenHook n = Int.ofNat n) :
    0 < token r u owner seq issuer ↔
    ∃ grant, u.auth.holder seq issuer owner = some grant ∧ u.frozen = false ∧
      authorized r u owner seq issuer grant = true ∧ 0 < u.tokenAmount := by
  cases h : u.auth.holder seq issuer owner <;>
    simp [token,available,plain,h,CommonStages.ite_eq_iff,and_assoc]
  rename_i grant
  cases frozen : u.frozen <;> cases ok : authorized r u owner seq issuer grant <;> simp [frozen,ok]

theorem strong_iff : strong r = true ↔
    Active r featureSingleAssetVault.id ∨ Active r featureConfidentialTransfer.id := by
  simp [strong,enabled_iff]

theorem token_funded (plain : ∀ n, u.tokenHook n = Int.ofNat n)
    (custom : x.gets.asset = .mpt seq issuer) (other : issuer ≠ x.account)
    (ok : claim r x (facts r u x f) = 0) :
    ∃ grant, u.auth.holder seq issuer x.account = some grant ∧
      u.frozen = false ∧ authorized r u x.account seq issuer grant = true ∧
      0 < u.tokenAmount := by
  have pass := funding ok
  simpa [passes,custom,other,token_iff plain] using pass


end XRPL.OfferFunds
