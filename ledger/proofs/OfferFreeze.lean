import OfferFunds

/-! MPT and vault-share lock propagation over the same holding references
    used for tradability, plus the account-to-vault fallback. -/
namespace XRPL.OfferFreeze
open OfferCreate
open Activation (Rules enabled Active enabled_iff)
open AmendmentTable (featureSingleAssetVault)

structure View where
  market : OfferTrade.View
  auth : OfferAuth.View
  locked : Nat → Nat → Nat → Bool
  frozenIOU : Nat → Nat → Nat → Bool

def reference (v : View) (seq issuer : Nat) : Option Asset := do
  let a ← v.market.issuance seq issuer
  match a.reference with
  | some key => (v.market.holding key).map (OfferTrade.underlying issuer)
  | none => (OfferAuth.underlying v.auth issuer).join

def blocked (r : Rules) (v : View) (fuel : Nat) (owner : Nat) (asset : Asset) : Bool :=
  match asset with
  | .issue c issuer => v.frozenIOU owner c issuer
  | .mpt seq issuer =>
    OfferTrade.frozen v.market asset != 0 || v.locked seq issuer owner ||
    (enabled r featureSingleAssetVault.id &&
      match fuel with
      | 0 => true
      | k+1 => (reference v seq issuer).any (fun underlying =>
        blocked r v k issuer underlying || blocked r v k owner underlying))

def code (r : Rules) (v : View) (owner : Nat) (asset : Asset) : Int :=
  if blocked r v 5 owner asset then (if asset.token then 192 else 137) else 0

def acceptFacts (r : Rules) (v : View) (x : Packet) (f : Facts) : Facts :=
  {f with accept := {f.accept with mptFrozen := code r v x.account x.pays.asset}}

variable {r : Rules} {v : View} {owner issuer seq k : Nat}
    {asset : Asset} {a : OfferTrade.Issuance} {x : Packet} {f : Facts}

theorem direct {id : Nat} (found : v.market.issuance seq issuer = some a)
    (ref : a.reference = some id) : reference v seq issuer =
    (v.market.holding id).map (OfferTrade.underlying issuer) := by
  simp [reference,found,ref]

theorem legacy (found : v.market.issuance seq issuer = some a)
    (none : a.reference = none) :
    reference v seq issuer = (OfferAuth.underlying v.auth issuer).join := by
  simp [reference,found,none]

theorem unlocked : blocked r v (k+1) owner (.mpt seq issuer) = false ↔
    OfferTrade.frozen v.market (.mpt seq issuer) = 0 ∧ v.locked seq issuer owner = false ∧
    (Active r featureSingleAssetVault.id → ∀ u, reference v seq issuer = some u →
      blocked r v k issuer u = false ∧ blocked r v k owner u = false) := by
  rw [blocked]
  cases ref : reference v seq issuer <;> cases on : enabled r featureSingleAssetVault.id <;>
    simp [← enabled_iff,on,and_assoc]

theorem limit (on : Active r featureSingleAssetVault.id) :
    blocked r v 0 owner (.mpt seq issuer) = true := by
  rw [blocked]
  simp [enabled_iff.mpr on]

theorem simple (off : ¬Active r featureSingleAssetVault.id) :
    blocked r v k owner (.mpt seq issuer) = false ↔
    OfferTrade.frozen v.market (.mpt seq issuer) = 0 ∧ v.locked seq issuer owner = false := by
  have disabled := Bool.eq_false_iff.mpr (fun h => off (enabled_iff.mp h))
  cases k <;> rw [blocked] <;> simp [disabled]

theorem code_iff : code r v owner asset = 0 ↔ blocked r v 5 owner asset = false := by
  cases asset <;> simp [code,Asset.token]

theorem accepted (ok : claim r x (acceptFacts r v x f) = 0)
    (custom : x.pays.asset = .mpt seq issuer) (other : issuer ≠ x.account) :
    blocked r v 5 x.account (.mpt seq issuer) = false := by
  obtain ⟨_,_,_,_,_,_,_,allowed,_⟩ := OfferAdmission.claim_iff.mp ok
  rw [custom] at allowed
  have token := ((OfferAccept.mpt_iff.mp (allowed rfl)).2 other).2
  simpa [acceptFacts,custom,code_iff] using token

theorem underlying_clear (ok : claim r x (acceptFacts r v x f) = 0)
    (custom : x.pays.asset = .mpt seq issuer) (other : issuer ≠ x.account)
    (on : Active r featureSingleAssetVault.id) (below : reference v seq issuer = some asset) :
    blocked r v 4 issuer asset = false ∧ blocked r v 4 x.account asset = false :=
  (unlocked.mp (accepted ok custom other)).2.2 on _ below


end XRPL.OfferFreeze
