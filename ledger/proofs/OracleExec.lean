import OracleApply

/-! Specialized oracle stages with a single row read for both claim and apply. -/
namespace XRPL.OracleExec

open OracleCheck OracleApply

structure Env where
  enabled : Bool
  close : Nat
  balance : Option Int
  requirement : Int → Int
  ops : Facts

def guardCode (old : Option Row) (code : Int) (next : Result) : Result :=
  if code = 0 then next else fail code old

def set (x : Packet) (old : Option Row) (v : Env) : Result :=
  guardCode old (gate v.enabled) <|
    guardCode old (flight x) <|
      guardCode old (claim x old v.close v.balance v.requirement) <|
        apply x old v.ops

def remove (a : Nat) (old : Option Row) (v : Env) : Result :=
  guardCode old (gate v.enabled) <|
    guardCode old deleteFlight <|
      guardCode old (deleteClaim a old v.balance.isSome) <|
        erase old v.ops

def units (old : Option Row) : Int :=
  match old with
  | none => 0
  | some r => OracleSeries.reserve r.data.length

def Restore (old : Option Row) (t : Result) :=
  t.code ≠ 0 → t.row = old ∧ t.delta = 0

def Simple (old : Option Row) := ∀ r, old = some r → OracleSeries.Distinct r.data

variable {x : Packet} {r : Row} {old : Option Row} {v : Env} {a : Nat}
  {t : Result} {c : Int}

theorem guard_iff : (guardCode old c t).code = 0 ↔ c = 0 ∧ t.code = 0 := by
  by_cases h : c = 0 <;> simp [guardCode, h, fail]

theorem guard_restore (h : Restore old t) : Restore old (guardCode old c t) := by
  by_cases g : c = 0
  · simpa [guardCode, g] using h
  · simp [guardCode, g, Restore, fail]

theorem set_restore : Restore old (set x old v) :=
  guard_restore (guard_restore (guard_restore apply_rollback))

theorem remove_restore : Restore old (remove a old v) :=
  guard_restore (guard_restore (guard_restore erase_rollback))

theorem set_iff : (set x old v).code = 0 ↔ v.enabled = true ∧ flight x = 0 ∧
    claim x old v.close v.balance v.requirement = 0 ∧ (apply x old v.ops).code = 0 := by
  simp only [set, guard_iff, gate_iff]

theorem remove_iff : (remove a old v).code = 0 ↔ v.enabled = true ∧
    v.balance ≠ none ∧ (∃ r, old = some r ∧ a = r.owner) ∧
    v.ops.removed = true ∧ v.ops.account = true := by
  simp only [remove, guard_iff, gate_iff, deleteFlight, deleteClaim_iff,
    erase_iff, Option.isSome_iff_ne_none]
  cases old <;> simp [and_assoc]

theorem set_applied (h : (set x old v).code = 0) : set x old v = apply x old v.ops := by
  obtain ⟨hg, hf, hc, _⟩ := set_iff.mp h
  simp [set, guardCode, gate_iff.mpr hg, hf, hc]

theorem remove_applied (h : (remove a old v).code = 0) :
    ∃ r, old = some r ∧ a = r.owner ∧ remove a old v = ⟨0, none, -units old⟩ := by
  obtain ⟨hg, hb, ⟨r, rfl, ho⟩, hr, ha⟩ := remove_iff.mp h
  refine ⟨r, rfl, ho, ?_⟩
  have hc : deleteClaim a (some r) v.balance.isSome = 0 :=
    deleteClaim_iff.mpr ⟨Option.isSome_iff_ne_none.mpr hb, r, rfl, ho⟩
  simp [remove, guardCode, gate_iff.mpr hg, deleteFlight, hc, erase, hr, ha, units]

theorem units_bound (old : Option Row) : 0 ≤ units old ∧ units old ≤ 2 := by
  cases old with
  | none => simp [units]
  | some r =>
    have := OracleSeries.reserve_bound r.data.length
    simp only [units]
    omega

theorem set_fresh (h : (set x none v).code = 0) :
    ∃ p, v.ops.page = some p ∧
      set x none v = ⟨0, some (fresh x v.ops p), units (some (fresh x v.ops p))⟩ := by
  obtain ⟨acc, hp⟩ := fresh_iff.mp (set_iff.mp h).2.2.2
  obtain ⟨p, eq⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hp)
  exact ⟨p, eq, (set_applied h).trans (fresh_result acc eq)⟩

theorem set_changed (h : (set x (some r) v).code = 0) :
    set x (some r) v = ⟨0, some (changed x r v.ops), adjustment x r⟩ :=
  (set_applied h).trans (change_result (set_iff.mp h).2.2.2)

theorem series_accepted (h : (set x old v).code = 0) :
    OracleSeries.test old.isSome x.data = true ∧ policy x old = 0 ∧
      0 < (series x old).count ∧ (series x old).count ≤ 10 := by
  obtain ⟨_, _, _, t, g, l, u, _⟩ := claim_iff.mp (set_iff.mp h).2.2.1
  exact ⟨t,g,l,u⟩

theorem reconcile (s : Simple old) (h : (set x old v).code = 0) :
    ∃ q, (set x old v).row = some q ∧ q.data.length = (series x old).count ∧
      (set x old v).delta = delta x old ∧
      units (some q) = units old + (set x old v).delta := by
  have t := (series_accepted h).1
  cases old with
  | none =>
    obtain ⟨p, _, eq⟩ := set_fresh h
    have hc : (fresh x v.ops p).data.length = (series x none).count :=
      (OracleSeries.create_count t v.ops.fixOrder).trans (OracleSeries.create_plan t).symm
    rw [eq]
    exact ⟨_, rfl, hc, by simp [delta, units, hc], by simp [units]⟩
  | some r =>
    have nd := s r rfl
    have hc : (changed x r v.ops).data.length = (series x (some r)).count :=
      OracleSeries.update_count nd t
    have c : adjustment x r = delta x (some r) := by
      unfold adjustment delta
      rw [OracleSeries.update_count nd t, OracleSeries.start_count nd]
      rfl
    rw [set_changed h]
    exact ⟨_, rfl, hc, c, by simp [units, hc, c, delta]; omega⟩

theorem affordable (s : Simple old) (h : (set x old v).code = 0) :
    ∃ b, v.balance = some b ∧ v.requirement ((set x old v).delta) ≤ b := by
  obtain ⟨_, _, _, eq, _⟩ := reconcile s h
  obtain ⟨b, hb, _, _, _, _, _, le⟩ := claim_iff.mp (set_iff.mp h).2.2.1
  exact ⟨b, hb, eq.symm ▸ le⟩

theorem set_units (s : Simple old) :
    units (set x old v).row = units old + (set x old v).delta := by
  by_cases h : (set x old v).code = 0
  · obtain ⟨_, eq, _, _, u⟩ := reconcile s h
    rw [eq, u]
  · obtain ⟨row, delta⟩ := set_restore h
    simp [row, delta]

theorem remove_units : units (remove a old v).row = units old + (remove a old v).delta := by
  by_cases h : (remove a old v).code = 0
  · obtain ⟨_, _, _, eq⟩ := remove_applied h
    rw [eq]
    simp only [units]
    omega
  · obtain ⟨row, delta⟩ := remove_restore h
    simp [row, delta]

end XRPL.OracleExec
