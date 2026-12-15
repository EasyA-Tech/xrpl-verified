import OfferAdmission

/-! Global freeze, token tradability and bounded vault-share inheritance. -/
namespace XRPL.OfferTrade
open OfferCreate
open Activation (Rules enabled Active enabled_iff)
open AmendmentTable (fixCleanup3_2_0)

structure Issuance where
  locked : Bool
  trade : Bool
  reference : Option Nat
  deriving DecidableEq, Repr

inductive Holding
  | token (sequence issuer : Nat)
  | line (currency low high : Nat)
  deriving DecidableEq, Repr

def underlying (issuer : Nat) : Holding → Asset
  | .token sequence account => .mpt sequence account
  | .line currency low high => .issue currency (if low ≠ issuer then low else high)

structure View where
  global : Nat → Option Bool
  issuance : Nat → Nat → Option Issuance
  holding : Nat → Option Holding

def frozen (v : View) : Asset → Int
  | .issue _ issuer =>
    if issuer ≠ 0 ∧ v.global issuer = some true then 137 else 0
  | .mpt n issuer =>
    if (v.issuance n issuer).any Issuance.locked then 192 else 0

def trade (r : Rules) (v : View) (fuel : Nat) (asset : Asset) : Int :=
  match asset with
  | .issue .. => 0
  | .mpt n issuer =>
    match v.issuance n issuer with
    | none => 160
    | some a =>
      if !a.trade then 139 else
      if !enabled r fixCleanup3_2_0.id then 0 else
      match a.reference with
      | none => 0
      | some ref =>
        match fuel with
        | 0 => 144
        | left+1 =>
          match v.holding ref with
          | none => -192
          | some h => trade r v left (underlying issuer h)

def Allowed (r : Rules) (v : View) (fuel : Nat) (asset : Asset) : Prop :=
  match asset with
  | .issue .. => True
  | .mpt n issuer => ∃ a, v.issuance n issuer = some a ∧ a.trade = true ∧
      (Active r fixCleanup3_2_0.id → ∀ ref, a.reference = some ref →
        match fuel with
        | 0 => False
        | left+1 => ∃ h, v.holding ref = some h ∧ Allowed r v left (underlying issuer h))

def facts (r : Rules) (v : View) (x : Packet) (f : Facts) : Facts :=
  {f with
    frozenPays := frozen v x.pays.asset
    frozenGets := frozen v x.gets.asset
    tradePays := trade r v 5 x.pays.asset
    tradeGets := trade r v 5 x.gets.asset}

variable {r : Rules} {v : View} {x : Packet} {f : Facts} {issuer n k : Nat}
    {asset : Asset} {a : Issuance} {ref : Nat}

theorem trade_iff : trade r v k asset = 0 ↔ Allowed r v k asset := by
  induction k generalizing asset with
  | zero =>
    cases asset with
    | issue => simp [trade,Allowed]
    | mpt seq id =>
      cases h : v.issuance seq id with
      | none => simp [trade,Allowed,h]
      | some p =>
        cases ht : p.trade <;> cases hr : p.reference <;>
          cases he : enabled r fixCleanup3_2_0.id <;>
          simp [trade,Allowed,h,ht,hr,← enabled_iff,he]
  | succ k ih =>
    cases asset with
    | issue => simp [trade,Allowed]
    | mpt seq id =>
      cases h : v.issuance seq id with
      | none => simp [trade,Allowed,h]
      | some p =>
        cases ht : p.trade <;> cases hr : p.reference <;>
          cases he : enabled r fixCleanup3_2_0.id <;>
          simp [trade,Allowed,h,ht,hr,← enabled_iff,he]
        rename_i key
        cases hh : v.holding key <;> simp [hh,ih]

theorem gate (found : v.issuance n issuer = some a) (grant : a.trade = true)
    (old : ¬Active r fixCleanup3_2_0.id) : trade r v k (.mpt n issuer) = 0 := by
  exact trade_iff.mpr (by rw [Allowed]; exact ⟨a,found,grant,fun on => (old on).elim⟩)

theorem inherited (found : v.issuance n issuer = some a) (grant : a.trade = true)
    (on : Active r fixCleanup3_2_0.id) (link : a.reference = some ref) :
    trade r v (k+1) (.mpt n issuer) =
      match v.holding ref with
      | none => -192
      | some h => trade r v k (underlying issuer h) := by
  rw [trade]
  simp only [found,grant,enabled_iff.mpr on,Bool.not_true,Bool.false_eq_true,if_false,link]

theorem depth (found : v.issuance n issuer = some a) (grant : a.trade = true)
    (on : Active r fixCleanup3_2_0.id) (link : a.reference = some ref) :
    trade r v 0 (.mpt n issuer) = 144 := by
  rw [trade]
  simp [found,grant,enabled_iff.mpr on,link]

theorem both (ok : claim r x (facts r v x f) = 0)
    (side : asset = x.pays.asset ∨ asset = x.gets.asset) :
    frozen v asset = 0 ∧ Allowed r v 5 asset := by
  obtain ⟨_,_,left,right,_,_,_,_,_,pays,gets⟩ := OfferAdmission.claim_iff.mp ok
  rcases side with rfl|rfl
  · exact ⟨left,trade_iff.mp pays⟩
  · exact ⟨right,trade_iff.mp gets⟩

theorem available (ok : claim r x (facts r v x f) = 0)
    (side : Asset.mpt n issuer = x.pays.asset ∨ Asset.mpt n issuer = x.gets.asset) :
    ∃ p, v.issuance n issuer = some p ∧ p.locked = false ∧ p.trade = true := by
  obtain ⟨no,allow⟩ := both ok side
  rw [Allowed] at allow
  obtain ⟨p,h,t,_⟩ := allow
  exact ⟨p,h,by simpa [frozen,h] using no,t⟩


end XRPL.OfferTrade
