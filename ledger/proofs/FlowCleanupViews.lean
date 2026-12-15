import FlowCleanup
import StrandSelectFunds

/-! Feed the cleanup decision with view-dependent owner funds and
LP authorization. Offer existence and expiration come from the base. -/
namespace XRPL.FlowCleanupViews
open FlowCleanup (Query Result clean before)
open StrandSelectFunds (Snapshot describe Loss)
open Activation (Rules)
open Stream (Book Entry)

structure Model where
  rules : Rules
  book : Book
  offer : Nat → Option Entry
  base : Nat → Snapshot
  atKey : Nat → Nat → Snapshot
  erase : Nat → Nat → Nat

def query (m : Model) : Query where
  old v k := (m.offer k).map (fun e => describe m.rules m.book e (m.base k) (m.atKey v k))
  erase := m.erase

def reason (m : Model) (k v : Nat) (e : Entry) : Prop :=
  let u := m.base k
  let w := m.atKey v k
  StreamFunds.observed m.rules u.funds e ≠ StreamFunds.observed m.rules w.funds e ∨
    Loss e.gets.asset e.owner u w ∨ Loss e.pays.asset e.owner u w

variable {m : Model} {start : Result} {removed : List Nat} {n : Nat} {checkFunds : Bool}

theorem eligible (v : Nat) : FlowCleanup.allowed (query m) checkFunds v n = false ↔
    checkFunds = true ∧ ∃ e, m.offer n = some e ∧ StreamFilter.Live m.book e ∧ reason m n v e := by
  cases eq : m.offer n <;>
    simp [FlowCleanup.allowed,query,eq,StrandSelectPrior.prior_iff,describe,
      StreamFilter.live,reason,Ne,StrandSelectFunds.code_eq,StrandSelectFunds.authorization]

theorem excluded (new : n ∉ start.permanent) (hit : n ∈ removed) :
    n ∉ (clean (query m) checkFunds start removed).permanent ↔
    checkFunds = true ∧ ∃ e, m.offer n = some e ∧ StreamFilter.Live m.book e ∧
      reason m n (before (query m) start.view removed n) e := by
  rw [← eligible,FlowCleanup.clean_mem]
  simp [new,hit]

theorem absent (hit : n ∈ removed) (miss : m.offer n = none) :
    n ∈ (clean (query m) checkFunds start removed).permanent := by
  rw [FlowCleanup.clean_mem]
  exact .inr ⟨hit,by simp [FlowCleanup.allowed,query,miss,StrandSelectPrior.prior]⟩

theorem expired (hit : n ∈ removed) {e : Entry} (old : m.offer n = some e)
    (dead : ¬ StreamFilter.Live m.book e) :
    n ∈ (clean (query m) checkFunds start removed).permanent := by
  rw [FlowCleanup.clean_mem]
  refine .inr ⟨hit,?_⟩
  rw [← Bool.not_eq_false,eligible]
  simp [old,dead]

end XRPL.FlowCleanupViews
