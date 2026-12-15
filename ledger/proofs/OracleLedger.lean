import OracleRow
import OracleReserve
import OracleDispatch

/-! A shared map of oracle documents, their owner-directory page observations and
    account counters. The outcome of the surrounding transaction is an input. -/
namespace XRPL.OracleLedger

open OracleCheck OracleApply OracleExec OracleRow OracleReserve
open OracleDispatch (Op source)
open AmendmentTable

abbrev Slot := Nat × Nat

def index : Op → Slot
  | .set x => (x.account, x.doc)
  | .delete a d => (a, d)

structure World where
  rows : Slot → Option Row
  pages : Slot → Option Nat
  counts : Nat → Counts

structure Context where
  rules : Activation.Rules
  request : GateDispatch.Request
  validity : CommonFlight.Validity
  close : Nat
  fees : Fees
  balance : Option Int
  page : Option Nat
  removed : Bool
  found : Bool
  keep : Bool

structure Event where
  op : Op
  ctx : Context

def slot (e : Event) := index e.op

def env (s : World) (e : Event) : Env :=
  let u := e.ctx
  let en := Activation.enabled u.rules
  ⟨en featurePriceOracle.id, u.close, u.balance, charge u.rules (s.counts (slot e).1) u.fees,
   ⟨en fixIncludeKeyletFields.id, en fixPriceOracleOrder.id, u.found, u.page, u.removed⟩⟩

def run (e : Event) := OracleDispatch.run e.ctx.rules e.ctx.request e.ctx.validity e.op

def localOp (op : Op) (row : Option Row) (v : Env) : Result :=
  match op with
  | .set x => set x row v
  | .delete a _ => remove a row v

def attempt (s : World) (e : Event) : Result :=
  guardCode (s.rows (slot e)) (run e) (localOp e.op (s.rows (slot e)) (env s e))

def Kept (s : World) (e : Event) : Prop :=
  e.ctx.keep = true ∧ e.ctx.request.dry = false ∧ (attempt s e).code = 0

instance (s : World) (e : Event) : Decidable (Kept s e) := by unfold Kept; infer_instance

def row (s : World) (e : Event) : Option Row :=
  if Kept s e then (attempt s e).row else s.rows (slot e)

def change (s : World) (e : Event) : Int :=
  if Kept s e then (attempt s e).delta else 0

def page (s : World) (e : Event) : Option Nat :=
  if Kept s e then
    match e.op with
    | .delete .. => none
    | .set _ => if (s.rows (slot e)).isSome then s.pages (slot e) else e.ctx.page
  else s.pages (slot e)

def step (s : World) (e : Event) : World :=
  ⟨fun k => if k = slot e then row s e else s.rows k,
   fun k => if k = slot e then page s e else s.pages k,
   fun a => if a = (slot e).1 then (s.counts a).move (change s e) else s.counts a⟩

def Coherent (s : World) :=
  ∀ k, AtKey k.1 k.2 (s.rows k) ∧ s.pages k = (s.rows k).map Row.page

variable {s : World} {e : Event} {k : Slot} {a d : Nat} {u : Context} {x : Packet}

theorem trial_iff : (attempt s e).code = 0 ↔
    run e = 0 ∧ (localOp e.op (s.rows (slot e)) (env s e)).code = 0 := guard_iff

theorem admitted (h : Kept s e) :
    Activation.enabled e.ctx.rules featurePriceOracle.id = true ∧
    OracleDispatch.step e.op = 0 ∧
    OracleDispatch.Common e.ctx.rules e.ctx.request e.ctx.validity e.op := by
  have h' := OracleDispatch.run_iff.mp (trial_iff.mp h.2.2).1
  exact ⟨gate_iff.mp h'.1, h'.2⟩

theorem specialized (h : Kept s e) :
    (localOp e.op (s.rows (slot e)) (env s e)).code = 0 ∧
    attempt s e = localOp e.op (s.rows (slot e)) (env s e) := by
  obtain ⟨g, l⟩ := trial_iff.mp h.2.2
  exact ⟨l, by simp only [attempt, guardCode, g, if_true]⟩

theorem set_kept (h : Kept s ⟨.set x, u⟩) :
    (set x (s.rows (x.account,x.doc)) (env s ⟨.set x,u⟩)).code = 0 := (specialized h).1

theorem delete_kept (h : Kept s ⟨.delete a d,u⟩) :
    (remove a (s.rows (a,d)) (env s ⟨.delete a d,u⟩)).code = 0 := (specialized h).1

theorem discarded (h : ¬Kept s e) : step s e = s := by
  have a : (fun k => if k = slot e then s.rows (slot e) else s.rows k) = s.rows := by
    funext k; split <;> simp_all
  have b : (fun k => if k = slot e then s.pages (slot e) else s.pages k) = s.pages := by
    funext k; split <;> simp_all
  simp [step, row, page, change, h, Counts.move, a, b]

theorem frame (h : k ≠ slot e) :
    (step s e).rows k = s.rows k ∧ (step s e).pages k = s.pages k := by simp [step, h]

theorem count_frame (h : a ≠ (slot e).1) : (step s e).counts a = s.counts a := by
  simp [step, h]

theorem rows_step : (step s e).rows (slot e) = row s e := by simp [step]

theorem pages_step : (step s e).pages (slot e) = page s e := by simp [step]

theorem counts_step :
    (step s e).counts (slot e).1 = (s.counts (slot e).1).move (change s e) := by simp [step]

theorem rows_kept (h : Kept s e) :
    (step s e).rows (slot e) = (localOp e.op (s.rows (slot e)) (env s e)).row := by
  rw [rows_step, row, if_pos h, (specialized h).2]

theorem change_kept (h : Kept s e) :
    change s e = (localOp e.op (s.rows (slot e)) (env s e)).delta := by
  rw [change, if_pos h, (specialized h).2]

theorem coherent (ok : Coherent s) (e : Event) : Coherent (step s e) := by
  intro k
  by_cases he : k = slot e
  · subst k
    by_cases h : Kept s e
    · obtain ⟨well,dir⟩ := ok (slot e)
      rw [rows_kept h, pages_step, page, if_pos h]
      rcases e with ⟨op,u⟩
      cases op with
      | set x =>
        have g := set_kept h
        simp only [slot, index, localOp] at *
        refine ⟨set_preserves well, ?_⟩
        cases eq : s.rows (x.account, x.doc) with
        | none =>
          rw [eq] at g
          obtain ⟨p, hp, fresh⟩ := set_fresh g
          exact by rw [fresh]; exact hp
        | some r =>
          rw [eq] at g dir
          rw [set_changed g]
          exact dir
      | delete a d =>
        have g := delete_kept h
        obtain ⟨_, _, _, eq⟩ := remove_applied g
        simp only [slot, index, localOp, eq]
        exact ⟨none_ok, rfl⟩
    · rw [discarded h]
      exact ok _
  · rw [(frame he).1, (frame he).2]
    exact ok k

theorem balance (ok : Coherent s) (e : Event) :
    units ((step s e).rows (slot e)) = units (s.rows (slot e)) + change s e := by
  by_cases h : Kept s e
  · rw [rows_kept h, change_kept h]
    have nd := simple (ok (slot e)).1
    rcases e with ⟨op, u⟩
    cases op with
    | set x => exact set_units nd
    | delete a d => exact remove_units
  · rw [discarded h, change, if_neg h, Int.add_zero]

theorem adj_bound (ok : Coherent s) (e : Event) :
    -2 ≤ change s e ∧ change s e ≤ 2 := by
  have := balance ok e
  have := units_bound ((step s e).rows (slot e))
  have := units_bound (s.rows (slot e))
  omega

theorem charge_matches (ok : Coherent s) (h : Kept s ⟨.set x,u⟩) :
    change s ⟨.set x,u⟩ = wordDelta x (s.rows (x.account,x.doc)) ∧
    ∃ b, u.balance = some b ∧
      charge u.rules (s.counts x.account) u.fees (change s ⟨.set x,u⟩) ≤ b := by
  have nd := simple (ok (x.account,x.doc)).1
  obtain ⟨_, _, _, c, _⟩ := reconcile nd (set_kept h)
  rw [change_kept h, word_exact]
  exact ⟨c, affordable nd (set_kept h)⟩

end XRPL.OracleLedger
