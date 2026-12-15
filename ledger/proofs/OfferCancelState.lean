import OfferCancelGate
import OfferIndex
import OfferReleaseJournal
import OfferRollback

/-! One direct cancellation. The provided world is the application view,
    so the sequence observed by preclaim is supplied separately. -/
namespace XRPL.OfferCancelState
open OfferCancel
open OfferDetach (Remove)
open AccountCreation (Account)

structure World (α : Type) where
  rows : Nat → Option Row
  accounts : Nat → Option Account
  dirs : α

structure Event where
  x : Packet
  rules : Activation.Rules
  request : GateDispatch.Request
  validity : CommonFlight.Validity
  table : DelegateGrant.Table
  sequence : Option Nat
  keep : Bool

variable {α : Type}

def address (e : Event) := OfferIndex.number (key e.x)
def old (w : World α) (e : Event) := w.rows (address e)
def owner (w : World α) (e : Event) := (w.accounts e.x.account).isSome
def gate (e : Event) := OfferCancelGate.check e.table e.rules e.request e.validity e.x

def attempt (rm : Remove α) (w : World α) (e : Event) : OfferDetach.Trace α :=
  if gate e = 0 ∧ claim e.x e.sequence = 0 ∧ owner w e then
    match old w e with
    | none => ⟨w.dirs,[]⟩
    | some r => OfferDetach.trial rm w.dirs r
  else ⟨w.dirs,[]⟩

def outcome (rm : Remove α) (w : World α) (e : Event) :=
  OfferCancelGate.evaluate e.table e.rules e.request e.validity e.x e.sequence
    (owner w e) (old w e) (attempt rm w e).bits

def retained (rm : Remove α) (w : World α) (e : Event) :=
  e.keep && !e.request.dry && (outcome rm w e).code == 0

def enabled (e : Event) := Activation.enabled e.rules AmendmentTable.featureSponsor.id

def step (rm : Remove α) (w : World α) (e : Event) : World α :=
  if retained rm w e then
    match old w e with
    | none => w
    | some r =>
      ⟨fun k => if k = address e then none else w.rows k,OfferRelease.roots (enabled e) w.accounts r,
        (attempt rm w e).staged⟩
  else w

variable {rm : Remove α} {w : World α} {e : Event} {r : Row} {id : Nat} {a : Account}

theorem empty (missing : old w e = none) : step rm w e = w := by
  simp [step,missing]

theorem kept_iff : retained rm w e = true ↔
    e.keep = true ∧ e.request.dry = false ∧ (outcome rm w e).code = 0 := by
  simp [retained,and_assoc]

theorem discarded (err : (outcome rm w e).code ≠ 0) : step rm w e = w := by
  simp [step,kept_iff,err]

theorem dry (test : e.request.dry = true) : step rm w e = w := by
  simp [step,kept_iff,test]

theorem frozen (skip : gate e ≠ 0 ∨ claim e.x e.sequence ≠ 0 ∨ owner w e = false) :
    attempt rm w e = ⟨w.dirs,[]⟩ := by
  rcases skip with h|h|h <;> simp [attempt,h]

theorem stages : (outcome rm w e).code = 0 ↔
    gate e = 0 ∧ claim e.x e.sequence = 0 ∧ owner w e = true ∧
      Removable (old w e) (attempt rm w e).bits := by
  rw [outcome,OfferCancelGate.evaluate_iff,execute_iff,← claim_iff]
  by_cases pass : gate e = 0
  · have positive := (OfferCancelGate.check_iff.mp pass).2.1
    simp only [gate,positive,true_and]
  change gate e = 0 ∧ _ ↔ _
  simp [pass]

theorem call (hit : old w e = some r) (f : gate e = 0)
    (c : claim e.x e.sequence = 0) (existsAccount : owner w e = true) :
    attempt rm w e = OfferDetach.trial rm w.dirs r := by
  simp [attempt,hit,f,c,existsAccount]

theorem result (hit : old w e = some r) (f : gate e = 0)
    (c : claim e.x e.sequence = 0) (existsAccount : owner w e = true) :
    outcome rm w e = OfferDetach.result rm w.dirs r := by
  have yes := flight_iff.mpr (OfferCancelGate.check_iff.mp f).2.1
  rw [outcome,call hit f c existsAccount]
  unfold gate at f
  simp [OfferCancelGate.evaluate,f,execute,yes,c,existsAccount,apply,hit,OfferDetach.result]

theorem retained_iff (hit : old w e = some r) : retained rm w e = true ↔
    e.keep = true ∧ e.request.dry = false ∧ gate e = 0 ∧ claim e.x e.sequence = 0 ∧
      owner w e = true ∧
      OfferDetach.run rm w.dirs r.index (refs r) = some (OfferDetach.trial rm w.dirs r).staged := by
  rw [kept_iff,stages]
  by_cases f : gate e = 0 <;> by_cases c : claim e.x e.sequence = 0 <;>
    by_cases h : owner w e = true <;> simp [f,c,h]
  rw [call hit f c h,hit,← OfferDetach.result_iff,OfferDetach.result,delete_iff]
  simp

theorem changed (diff : step rm w e ≠ w) : retained rm w e = true ∧
    ∃ row, old w e = some row ∧ old (step rm w e) e = none ∧
      OfferDetach.run rm w.dirs row.index (refs row) = some (step rm w e).dirs ∧
      (outcome rm w e).attempts = refs row := by
  have saved : retained rm w e = true := by
    apply Decidable.byContradiction
    intro no
    exact diff (by simp [step,no])
  refine ⟨saved,?_⟩
  cases hit : old w e with
  | none => exact (diff (empty hit)).elim
  | some row =>
    obtain ⟨_,_,f,c,own,ok⟩ := (retained_iff hit).mp saved
    refine ⟨row,rfl,?_,?_,?_⟩
    · rw [step,if_pos saved,hit]
      simp [old]
    · rw [step,if_pos saved,hit]
      exact (show OfferDetach.run rm w.dirs row.index (refs row) =
        some (attempt rm w e).staged from by rw [call hit f c own,ok])
    · rw [result hit f c own,(OfferDetach.result_success ok).1]

theorem frame {k : Nat} (away : k ≠ address e) :
    (step rm w e).rows k = w.rows k := by
  cases h : old w e <;> cases save : retained rm w e <;> simp [step,save,h,away]

theorem once (diff : step rm w e ≠ w) (rm' : Remove α) (later : Event)
    (same : key later.x = key e.x) :
    step rm' (step rm w e) later = step rm w e := by
  obtain ⟨_,_,gone,_,_⟩ := (changed diff).2
  apply empty
  simp only [old,address,same]
  exact gone

theorem counter (hit : old w e = some r) (saved : retained rm w e = true)
    (view : OfferRelease.ReadyView (enabled e) w.accounts r) (found : w.accounts id = some a) :
    (step rm w e).accounts id = some (OfferRelease.release id a r) := by
  rw [step,if_pos saved,hit]
  exact OfferRelease.lookup view found

theorem authorized {d : Nat} (hit : old w e = some r)
    (keyed : OfferIndex.At (key e.x) (old w e)) (sent : e.request.tx.delegate = some d)
    (saved : retained rm w e = true) :
    r.account = e.x.account ∧ r.sequence = e.x.offerSequence ∧ r.index = address e ∧
    d ≠ r.account ∧ ∃ grant, e.table r.account d = some grant ∧ 9 ∈ grant.permissions := by
  have pass := (stages.mp (kept_iff.mp saved).2.2).1
  obtain ⟨_,other,grant⟩ := OfferCancelGate.delegated sent pass
  have own : r.account = e.x.account := congrArg Prod.fst (keyed.1 r hit)
  exact ⟨own,congrArg Prod.snd (keyed.1 r hit),keyed.2 r hit,by rwa [own],by rwa [own]⟩

end XRPL.OfferCancelState
