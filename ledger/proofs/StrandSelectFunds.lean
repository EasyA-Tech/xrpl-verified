import StrandSelectPrior
import StreamFunds

/-! Derive the prior-pass flag from the two views of the same offer.
Funds are encoded injectively since this use only observes equality. -/
namespace XRPL.StrandSelectFunds
open StrandSelectPrior (Offer Auth lost prior)
open Stream (Book Entry)
open StreamFunds (observed)
open OfferCreate (Asset)
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_5_0)

structure Snapshot where
  funds : StreamFunds.View
  lp : Nat → Asset → Bool

def code (x : Int) : Nat := 2*x.natAbs + if x < 0 then 1 else 0

def auth (a : Asset) (id : Nat) (u v : Snapshot) : Auth :=
  ⟨!a.token,a.native,u.lp id a,v.lp id a⟩

def describe (r : Rules) (b : Book) (e : Entry) (u v : Snapshot) : Offer :=
  ⟨e.expiration.any (· ≤ b.expire),code (observed r u.funds e),code (observed r v.funds e),
    auth e.gets.asset e.owner u v,auth e.pays.asset e.owner u v⟩

def withheld (r : Rules) (b : Book) (e : Entry) (u v : Snapshot) : Bool :=
  prior (enabled r fixCleanup3_5_0.id) (some (describe r b e u v))

def Loss (a : Asset) (id : Nat) (u v : Snapshot) :=
  Stream.integral a = false ∧ u.lp id a = true ∧ v.lp id a = false

variable {r : Rules} {b : Book} {e : Entry} {u v : Snapshot}

theorem code_eq (x y : Int) : code x = code y ↔ x = y := by
  unfold code
  split <;> split <;> omega

theorem authorization (a : Asset) (id : Nat) : lost (auth a id u v) = true ↔ Loss a id u v := by
  rw [StrandSelectPrior.lost_iff]
  simp [auth,Loss,Stream.integral,and_assoc,and_left_comm,and_comm]

theorem withheld_iff : withheld r b e u v = true ↔
    enabled r fixCleanup3_5_0.id = true ∧ StreamFilter.Live b e ∧
      (observed r u.funds e ≠ observed r v.funds e ∨
        Loss e.gets.asset e.owner u v ∨ Loss e.pays.asset e.owner u v) := by
  rw [withheld,StrandSelectPrior.prior_iff]
  simp [describe,StreamFilter.live,Ne,code_eq,authorization]

theorem native {issuer : Nat} (kind : e.gets.asset = .issue 0 issuer) :
    withheld r b e u v = true ↔ enabled r fixCleanup3_5_0.id = true ∧
      StreamFilter.Live b e ∧ (u.funds.holdings.liquid ≠ v.funds.holdings.liquid ∨
        Loss e.pays.asset e.owner u v) := by
  rw [withheld_iff]
  simp [kind,observed,Loss,Stream.integral,Asset.native]

theorem issuer {currency : Nat} (nonzero : currency ≠ 0)
    (kind : e.gets.asset = .issue currency e.owner) :
    withheld r b e u v = true ↔ enabled r fixCleanup3_5_0.id = true ∧
      StreamFilter.Live b e ∧ (Loss e.gets.asset e.owner u v ∨ Loss e.pays.asset e.owner u v) := by
  cases currency with
  | zero => contradiction
  | succ n => simp [withheld_iff,observed,kind]

theorem permanent {q : Nat} (matchFunds : StreamFunds.Matches r v.funds u.funds e)
    (basic : StreamFilter.Basic r b e) (access : StreamFilter.Access r b e)
    (skip : Stream.classify r b q e = .skip .unfunded true) :
    withheld r b e u v = true ↔ enabled r fixCleanup3_5_0.id = true ∧ StreamFilter.Live b e ∧
      (Loss e.gets.asset e.owner u v ∨ Loss e.pays.asset e.owner u v) := by
  have same := ((StreamFunds.permanent matchFunds basic access).mp skip).2
  simp [withheld_iff,same]

end XRPL.StrandSelectFunds
