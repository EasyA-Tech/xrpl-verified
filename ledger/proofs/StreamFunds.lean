import StreamDust
import OfferFunds

/-! Funding observations on both views, including MPT issuer capacity. -/
namespace XRPL.StreamFunds
open Stream
open StreamFilter (Eligible)
open OfferCreate (Asset Amount)
open Activation (Rules)
variable {r : Rules} {b : Book} {e : Entry} {q issuer seq c : Nat}

structure Supply where
  maximum : Option Nat
  outstanding : Nat

def available (s : Supply) : Int :=
  Int.ofNat (s.maximum.getD (2^63-1)) - Int.ofNat s.outstanding

structure View where
  holdings : OfferFunds.Funds
  supply : Option Supply
  selfIssue : Int → Int

def observed (r : Rules) (u : View) (e : Entry) : Int :=
  match e.gets.asset with
  | .issue 0 _ => u.holdings.liquid
  | .issue _ issuer => if e.owner = issuer then units e.gets
    else OfferFunds.line r u.holdings e.owner issuer
  | .mpt seq issuer =>
    if e.owner = issuer then (u.supply.map (fun s => u.selfIssue (available s))).getD 0
    else OfferFunds.token r u.holdings e.owner seq issuer

def Matches (r : Rules) (u v : View) (e : Entry) :=
  (0 < observed r u e ↔ (funds e false).positive = true) ∧
  (observed r u e = observed r v e ↔ unchanged e = true)

variable {u v : View}

theorem positive (obs : Matches r u v e) (yes : Eligible r b q e) :
    0 < observed r u e := obs.1.mpr yes.1.2.2

theorem native (obs : Matches r u v e) (yes : Eligible r b q e)
    (kind : e.gets.asset = .issue 0 issuer) :
    0 < u.holdings.liquid := by simpa [observed,kind] using positive obs yes

theorem line (obs : Matches r u v e) (yes : Eligible r b q e)
    (kind : e.gets.asset = .issue c issuer) (iou : c ≠ 0) (other : e.owner ≠ issuer)
    (plain : ∀ n, u.holdings.iouHook n = n) :
    OfferFunds.usable r u.holdings issuer = true ∧
      ∃ n, u.holdings.lineBalance = some n ∧ (if issuer < e.owner then n < 0 else 0 < n) := by
  apply (OfferFunds.line_iff plain).mp
  cases c with
  | zero => contradiction
  | succ c => simpa [observed,kind,other] using positive obs yes

theorem mpt (obs : Matches r u v e) (yes : Eligible r b q e)
    (kind : e.gets.asset = .mpt seq issuer) (other : e.owner ≠ issuer)
    (plain : ∀ n, u.holdings.tokenHook n = Int.ofNat n) :
    ∃ grant, u.holdings.auth.holder seq issuer e.owner = some grant ∧
      u.holdings.frozen = false ∧ OfferFunds.authorized r u.holdings e.owner seq issuer grant = true ∧
      0 < u.holdings.tokenAmount := by
  apply (OfferFunds.token_iff plain).mp
  simpa [observed,kind,other] using positive obs yes

theorem capacity (obs : Matches r u v e) (yes : Eligible r b q e)
    (kind : e.gets.asset = .mpt seq e.owner) (plain : ∀ n, u.selfIssue n = n) :
    ∃ s, u.supply = some s ∧ s.outstanding < s.maximum.getD (2^63-1) := by
  have h := positive obs yes
  cases supply : u.supply <;> simp [observed,kind,supply,available,plain] at h ⊢
  omega

theorem permanent (obs : Matches r u v e)
    (ok : StreamFilter.Basic r b e) (dom : StreamFilter.Access r b e) :
    classify r b q e = .skip .unfunded true ↔
      observed r u e ≤ 0 ∧ observed r u e = observed r v e := by
  rw [StreamFilter.unfunded_iff,obs.2,← Int.not_lt,obs.1]
  simp [ok,dom,eq_comm (a := true) (b := unchanged e)]

end XRPL.StreamFunds
