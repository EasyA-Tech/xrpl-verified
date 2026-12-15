import OfferFreeze
import OfferDispatch

/-! A common projection for the helper specializations and both domain stages. -/
namespace XRPL.OfferView
open OfferCreate
open Activation (Rules)
open OfferFreeze (View)
open CommonFlight (Validity)

structure Context where
  view : View
  funding : OfferFunds.Funds
  observations : Facts
  grants : DelegateGrant.Table

/-- The view's account and credential lookups feed both strong and weak checks.
    The IOU funding path keeps its distinct freeze observation. -/
def funds (c : Context) (r : Rules) (x : Packet) : OfferFunds.Funds :=
  {c.funding with
    auth := c.view.auth
    frozen := if x.gets.asset.token then OfferFreeze.blocked r c.view 5 x.account x.gets.asset
              else c.funding.frozen}

def raw (c : Context) : Facts := {c.observations with close := c.view.auth.close}

def domain (c : Context) (r : Rules) (x : Packet) :=
  OfferDomain.facts r x (raw c) c.view.auth.credentials

def facts (c : Context) (r : Rules) (x : Packet) :=
  OfferTrade.facts r c.view.market x
    (OfferFunds.facts r (funds c r x) x
      (OfferAuth.facts r c.view.auth x
        (OfferFreeze.acceptFacts r c.view x (domain c r x))))

def review (c : Context) (r : Rules) (x : Packet) :=
  OfferDomain.review r x (raw c) c.view.auth.credentials

def passes (c : Context) (r : Rules) (x : Packet) (q : GateDispatch.Request) (v : Validity) :=
  CommonFlight.first [OfferDispatch.permission c.grants r q v x,
    claim r x (facts c r x), review c r x]

variable {c : Context} {r : Rules} {x : Packet} {q : GateDispatch.Request}
    {v : Validity} {issuer seq id : Nat}

theorem passes_iff : passes c r x q v = 0 ↔
    OfferDispatch.run r q v x = 0 ∧ DelegateGrant.allows c.grants x.account q.tx.delegate 7 ∧
    claim r x (facts c r x) = 0 ∧ review c r x = 0 := by
  simp [passes,CommonFlight.first_iff,OfferDispatch.permission_iff,and_assoc]

theorem available (ok : claim r x (facts c r x) = 0)
    (side : Asset.mpt seq issuer = x.pays.asset ∨ Asset.mpt seq issuer = x.gets.asset) :
    ∃ p, c.view.market.issuance seq issuer = some p ∧ p.locked = false ∧ p.trade = true :=
  OfferTrade.available ok side

theorem member (ok : passes c r x q v = 0) (dom : x.domain = some id) :
    CredAccess.access c.view.auth.credentials c.view.auth.close id x.account = 0 := by
  obtain ⟨flightOK,_,claimOK,reviewOK⟩ := passes_iff.mp ok
  obtain ⟨_,_,_,_,_,_,_,_,domainOK,_⟩ := OfferAdmission.claim_iff.mp claimOK
  have pass := (OfferDispatch.run_iff.mp flightOK).2.1
  exact (OfferDomain.ready (s := c.view.auth.credentials) (f := raw c) dom pass).mp
    ⟨domainOK,reviewOK⟩

theorem funded (ok : claim r x (facts c r x) = 0) :
    OfferFunds.passes r (funds c r x) x = true := by
  cases h : OfferFunds.passes r (funds c r x) x with
  | true => rfl
  | false =>
    obtain ⟨n,eq⟩ := OfferAdmission.funded ok h
    simp [OfferFunds.passes,eq] at h

theorem acceptable (ok : claim r x (facts c r x) = 0) (custom : x.pays.asset = .mpt seq issuer)
    (other : issuer ≠ x.account) :
    OfferAuth.require r c.view.auth x.account false 5 (.mpt seq issuer) = 0 ∧
    OfferFreeze.blocked r c.view 5 x.account (.mpt seq issuer) = false := by
  obtain ⟨_,_,_,_,_,_,_,allowed,_⟩ := OfferAdmission.claim_iff.mp ok
  rw [custom] at allowed
  have both := (OfferAccept.mpt_iff.mp (allowed rfl)).2 other
  change OfferAuth.require r c.view.auth x.account false 5 x.pays.asset = 0 ∧
    OfferFreeze.code r c.view x.account x.pays.asset = 0 at both
  rwa [custom,OfferFreeze.code_iff] at both

theorem liquid (ok : claim r x (facts c r x) = 0) (native : x.gets.asset = .issue 0 issuer) :
    0 < c.funding.liquid :=
  (OfferFunds.native (u := funds c r x) (r := r) native).mp (funded ok)

theorem positive (ok : claim r x (facts c r x) = 0) (custom : x.gets.asset = .mpt seq issuer)
    (other : issuer ≠ x.account) (plain : ∀ n, c.funding.tokenHook n = Int.ofNat n) :
    OfferFreeze.blocked r c.view 5 x.account (.mpt seq issuer) = false ∧
    0 < c.funding.tokenAmount ∧
    ∃ grant, c.view.auth.holder seq issuer x.account = some grant ∧
      OfferFunds.authorized r (funds c r x) x.account seq issuer grant = true := by
  have amount : 0 < OfferFunds.token r (funds c r x) x.account seq issuer := by
    simpa [OfferFunds.passes,custom,other] using funded ok
  obtain ⟨grant,held,frozen,allowed,pos⟩ :=
    (OfferFunds.token_iff (u := funds c r x) plain).mp amount
  exact ⟨by simpa [funds,custom,Asset.token] using frozen,pos,grant,held,allowed⟩


end XRPL.OfferView
