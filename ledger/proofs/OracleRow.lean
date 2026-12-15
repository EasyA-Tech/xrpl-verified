import OracleExec

/-! Local invariants for retained entries, independently of the chosen ordering rule. -/
namespace XRPL.OracleRow

open OracleCheck OracleApply OracleExec OracleSeries

def Well (a d : Nat) (r : Row) : Prop :=
  r.owner = a ∧ (r.doc = none ∨ r.doc = some d) ∧
  Size (some r.provider) 256 ∧ Size r.uri 256 ∧ Size (some r.assetClass) 16 ∧
  0 < r.data.length ∧ r.data.length ≤ 10 ∧ Distinct r.data ∧ ∀ e ∈ r.data, Valid e

def AtKey (a d : Nat) (old : Option Row) : Prop :=
  ∀ r, old = some r → Well a d r

def Tagged (d : Nat) (r : Row) : Prop := r.doc = some d

variable {x : Packet} {r q : Row} {old : Option Row} {v : Env} {a d : Nat}

theorem simple (ok : AtKey a d old) : Simple old :=
  fun row eq => (ok row eq).2.2.2.2.2.2.2.1

theorem none_ok : AtKey a d none := by simp [AtKey]

theorem some_ok : AtKey a d (some r) ↔ Well a d r := by simp [AtKey]

theorem doc_fresh {p : Nat} :
    (fresh x v.ops p).doc = none ∨ (fresh x v.ops p).doc = some x.doc := by
  cases g : v.ops.fixKey <;> simp [fresh, OracleApply.key, g]

theorem doc_changed (g : r.doc = none ∨ r.doc = some x.doc) :
    (changed x r v.ops).doc = none ∨ (changed x r v.ops).doc = some x.doc := by
  rcases g with e | e <;> cases h : v.ops.fixKey <;> simp [changed, OracleApply.key, e, h]

theorem prefer_uri {x y : Option (List Nat)} {n : Nat} (u : Size x n) (w : Size y n) :
    Size (x <|> y) n := by
  cases x with
  | none => exact w
  | some _ => exact u

theorem required_fields {s : Option (List Nat)} {n : Nat} (u : Size s n) (g : s ≠ none) :
    Size (some (s.getD [])) n := by
  cases s with
  | none => contradiction
  | some _ => exact u

theorem set_success (ok : AtKey x.account x.doc old) (h : (set x old v).code = 0) :
    ∃ row, (set x old v).row = some row ∧ Well x.account x.doc row ∧
      row.time = x.time ∧ (v.ops.fixKey = true → Tagged x.doc row) ∧
      (v.ops.fixOrder = true ∨ old ≠ none → Ordered row.data) := by
  obtain ⟨t, pc, lo, hi⟩ := series_accepted h
  obtain ⟨_, _, pr, ur, ac⟩ := flight_iff.mp (set_iff.mp h).2.1
  cases old with
  | none =>
    obtain ⟨p, _, eq⟩ := set_fresh h
    obtain ⟨hp, hc⟩ := policy_none.mp pc
    have len : (create v.ops.fixOrder x.data).length = (series x none).count :=
      (create_count t _).trans (create_plan t).symm
    rw [eq]
    refine ⟨fresh x v.ops p, rfl, ?_, rfl, ?_, ?_⟩
    · exact ⟨rfl, doc_fresh, required_fields pr hp, ur, required_fields ac hc,
        len.symm ▸ lo, len.symm ▸ hi, create_distinct t _, create_valid t _⟩
    · intro e
      simp [Tagged, fresh, OracleApply.key, e]
    · rintro (e | e)
      · simp only [fresh, e]
        exact create_order _
      · contradiction
  | some r =>
    obtain ⟨own, doc, prov, uri, cls, _, _, nd, valid⟩ := ok r rfl
    have len : (update r.data x.data).length = (series x (some r)).count := update_count nd t
    rw [set_changed h]
    refine ⟨changed x r v.ops, rfl, ?_, rfl, ?_, fun _ => update_order _ _⟩
    · exact ⟨own, doc_changed doc, prov, prefer_uri ur uri, cls, len.symm ▸ lo, len.symm ▸ hi,
        update_distinct _ _, update_valid nd valid t⟩
    · intro e
      rcases doc with hd | hd <;> simp [Tagged, changed, OracleApply.key, e, hd]

theorem set_preserves (ok : AtKey x.account x.doc old) : AtKey x.account x.doc (set x old v).row := by
  by_cases h : (set x old v).code = 0
  · obtain ⟨q, eq, well, _⟩ := set_success ok h
    rw [eq, some_ok]
    exact well
  · rwa [(set_restore h).1]

theorem delete_preserves (ok : AtKey a d old) : AtKey a d (remove a old v).row := by
  by_cases h : (remove a old v).code = 0
  · obtain ⟨_, _, _, eq⟩ := remove_applied h
    rw [eq]
    exact none_ok
  · rwa [(remove_restore h).1]

theorem update_fields (h : (set x (some r) v).code = 0)
    (eq : (set x (some r) v).row = some q) :
    q.owner = r.owner ∧ q.provider = r.provider ∧ q.assetClass = r.assetClass ∧
    q.page = r.page ∧ q.uri = (x.uri <|> r.uri) ∧ r.time < q.time ∧ q.time = x.time ∧
    (r.doc ≠ none → q.doc = r.doc) ∧ Ordered q.data := by
  have lt := (policy_some.mp (series_accepted h).2.1).1
  rw [set_changed h] at eq
  cases eq
  refine ⟨rfl, rfl, rfl, rfl, rfl, lt, rfl, ?_, update_order _ _⟩
  cases d : r.doc <;> simp [changed, d]

theorem prices (ok : Distinct r.data) (h : (set x (some r) v).code = 0)
    (eq : (set x (some r) v).row = some q) :
    (∀ e ∈ x.data, read (OracleSeries.key e) q.data =
       if e.price.isNone then none else some e) ∧
    (∀ k, k ∉ keys x.data → read k q.data = (read k r.data).map clear) := by
  have t := (series_accepted h).1
  rw [set_changed h] at eq
  cases eq
  exact ⟨fun _ mem => updated ok t mem, fun _ abs => omitted ok abs⟩

theorem current (h : (set x old v).code = 0) (eq : (set x old v).row = some q) :
    300 ≤ v.close ∧ v.close + 946684500 ≤ q.time ∧ q.time ≤ v.close + 946685100 := by
  obtain ⟨_, _, tc, _⟩ := claim_iff.mp (set_iff.mp h).2.2.1
  have t : q.time = x.time := by
    cases old with
    | none =>
      obtain ⟨_, _, fresh⟩ := set_fresh h
      rw [fresh] at eq
      cases eq
      rfl
    | some r => exact (update_fields h eq).2.2.2.2.2.2.1
  rw [t]
  exact timeCheck_iff.mp tc

theorem value_origin (ok : AtKey x.account x.doc old) (h : (set x old v).code = 0)
    (eq : (set x old v).row = some q) (e : Entry) (m : e ∈ q.data) (p : e.price ≠ none) :
    e ∈ x.data := by
  cases old with
  | none =>
    obtain ⟨_, _, fresh⟩ := set_fresh h
    rw [fresh] at eq
    cases eq
    exact (create_perm (series_accepted h).1 v.ops.fixOrder).mem_iff.mp m
  | some r =>
    have nd := simple ok r rfl
    have g := (series_accepted h).1
    rw [set_changed h] at eq
    cases eq
    rcases (update_mem nd g).mp m with ⟨mem,_⟩|⟨a,_,_,rfl⟩
    · exact mem
    · exact (p rfl).elim

end XRPL.OracleRow
