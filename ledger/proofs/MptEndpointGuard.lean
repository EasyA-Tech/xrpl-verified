import MptEndpointPolicy
import StepPolicyFees

/-! Integrate legacy authorization, vault freeze inheritance, trade and transfer.
    The account, issuance and trust-line projections must refer to one ledger. -/
namespace XRPL.MptEndpointGuard
open MptEndpoint MptEndpointCheck MptEndpointPolicy
open Activation (Rules Active enabled enabled_iff)
open AmendmentTable (featureSingleAssetVault)
open StepPolicyCheck (Seen)

structure View where
  auth : OfferAuth.View
  rights : StepPolicyTransfer.View
  fees : StepPolicyFees.View
  locked : Nat → Nat → Nat → Bool
  issueFrozen : Nat → Nat → Nat → Bool

def globalLock (v : View) (n i : Nat) :=
  (v.rights.trade.issuance n i).any OfferTrade.Issuance.locked

def underlying (v : View) (n i : Nat) : Option OfferCreate.Asset := do
  let t ← v.rights.trade.issuance n i
  match t.reference with
  | none => (OfferAuth.underlying v.auth i).join
  | some k => (v.rights.trade.holding k).map (OfferTrade.underlying i)

def vault (r : Rules) (v : View) (a n i : Nat) : Nat → Bool
  | 0 => enabled r featureSingleAssetVault.id
  | k+1 =>
    enabled r featureSingleAssetVault.id &&
    (match underlying v n i with
    | none => false
    | some (.issue c u) => v.issueFrozen i c u || v.issueFrozen a c u
    | some (.mpt p u) =>
      globalLock v p u || v.locked i p u || v.locked a p u ||
        vault r v i p u k || vault r v a p u k)

def frozen (r : Rules) (v : View) (a n i k : Nat) :=
  globalLock v n i || v.locked a n i || vault r v a n i k

def project (r : Rules) (v : View) (c : Context) (f : Facts) : Facts :=
  {f with
    existsSrc := (v.auth.account c.src).isSome
    globalLock := globalLock v c.sequence c.issuer
    individual := v.locked (holder c) c.sequence c.issuer
    vault := vault r v (holder c) c.sequence c.issuer 5
    authSrc := legacy r v.auth c.src 5 (asset c)
    authDst := legacy r v.auth c.dst 5 (asset c)
    frozen := frozen r v (holder c) c.sequence c.issuer 5
    transfer := transfer r v.rights (holder c) c.strandDst 5 (asset c)
    trade := OfferTrade.trade r v.rights.trade 5 (asset c)
    rate := StepPolicyFees.base v.fees (asset c)}

variable {r : Rules} {v : View} {a i n p u k : Nat}
  {c : Context} {f : Facts} {s : Seen}

theorem reference {t : OfferTrade.Issuance} {ref : Nat}
    (found : v.rights.trade.issuance n i = some t) (h : t.reference = some ref) :
    underlying v n i = (v.rights.trade.holding ref).map (OfferTrade.underlying i) := by
  simp [underlying,found,h]

theorem fallback {t : OfferTrade.Issuance}
    (found : v.rights.trade.issuance n i = some t) (h : t.reference = none) :
    underlying v n i = (OfferAuth.underlying v.auth i).join := by
  simp [underlying,found,h]

theorem inherited (linked : underlying v n i = some (.mpt p u)) (on : Active r featureSingleAssetVault.id) :
    vault r v a n i (k+1) = true ↔
      frozen r v i p u k = true ∨ frozen r v a p u k = true := by
  simp [vault,linked,enabled_iff.mpr on,frozen,or_assoc,or_left_comm,or_comm]

theorem guard_rate (r : Rules) (v : View) (c : Context) (f : Facts) :
    one ≤ (project r v c f).rate := by
  change StepPolicy.one ≤ StepPolicy.one + _
  exact Nat.le_add_right _ _

theorem bounded (ok : StepPolicyFees.Bounded v.fees) :
    one ≤ (project r v c f).rate ∧ (project r v c f).rate ≤ 2 * one :=
  StepPolicyFees.base_range ok (asset c)

theorem direct_holder (yes : payment c (project r v c f) = 0) (h : holders c = true) :
    frozen r v (holder c) c.sequence c.issuer 5 = false ∧
    Through r v.rights (holder c) c.strandDst 5 (asset c) := by
  have dir : direct c = true := by simp only [holders,Bool.and_eq_true] at h;exact h.1.1
  obtain ⟨clear,can⟩ := (pay_iff.mp yes).2.2.1.1 dir h
  exact ⟨clear,transfer_iff.mp can⟩

theorem traded (yes : payment c (project r v c f) = 0) (h : direct c = false) :
    OfferTrade.Allowed r v.rights.trade 5 (asset c) :=
  OfferTrade.trade_iff.mp ((pay_iff.mp yes).2.2.1.2 h)

theorem endpoints (yes : (MptEndpoint.check c (project r v c f) s).1 = 0)
    (pay : c.crossing = false) :
    (c.src ≠ c.issuer → legacy r v.auth c.src 5 (asset c) = 0) ∧
    (c.dst ≠ c.issuer → legacy r v.auth c.dst 5 (asset c) = 0) ∧
    ∃ t, v.auth.issue c.sequence c.issuer = some t := by
  obtain ⟨early,_,_,_,_,h⟩ := ok.mp yes
  obtain ⟨a,b,_⟩ := h pay
  refine ⟨a,b,?_⟩
  cases eq : v.auth.issue c.sequence c.issuer with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have missing (x : Nat) : legacy r v.auth x 5 (asset c) = 160 := auth_absent eq
    by_cases own : c.src = c.issuer
    · have diff : c.dst ≠ c.issuer := fun x => early.2.2.1 (own.trans x.symm)
      exact absurd ((missing c.dst).symm.trans (b diff)) (by decide)
    exact absurd ((missing c.src).symm.trans (a own)) (by decide)

theorem no_transfer (h : holders c = true)
    (no : ¬ Through r v.rights (holder c) c.strandDst 5 (asset c)) :
    payment c (project r v c f) ≠ 0 := fun eq => no (direct_holder eq h).2

end XRPL.MptEndpointGuard
