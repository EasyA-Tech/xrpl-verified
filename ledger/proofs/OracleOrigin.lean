import OracleHistory

/-! Provenance uses the latest retained update to one document. -/
namespace XRPL.OracleOrigin

open OracleLedger OracleHistory OracleSeries OracleExec OracleRow OracleCheck OracleApply

abbrev Source := Packet × Nat

def From (k : Slot) (r : Row) (x : Packet) (close : Nat) : Prop :=
  (x.account, x.doc) = k ∧ r.time = x.time ∧
  300 ≤ close ∧ close + 946684500 ≤ r.time ∧ r.time ≤ close + 946685100 ∧
  (∀ e, e.price ≠ none → (e ∈ r.data ↔ e ∈ x.data)) ∧
  (∀ e ∈ x.data, e.price = none → OracleSeries.key e ∉ keys r.data)

def Origin (k : Slot) (r : Option Row) (src : Option Source) :=
  match r, src with
  | some q, some (x,c) => From k q x c
  | none, none => True
  | _, _ => False

def recordAt (e : Event) : Option Source :=
  match e.op with
  | .set x => some (x, e.ctx.close)
  | .delete .. => none

def revise (k : Slot) (s : World) (src : Option Source) (e : Event) :=
  if k = slot e ∧ Kept s e then recordAt e else src

def latest (k : Slot) (s : World) (src : Option Source) : List Event → Option Source
  | [] => src
  | e :: es => latest k (step s e) (revise k s src e) es

variable {s : World} {k : Slot} {e : Event} {src : Option Source} {old : Option Row}
    {v : Env} {x : Packet} {q : Row} {es : List Event}

theorem accepted_prices (ok : AtKey x.account x.doc old) (h : (set x old v).code = 0)
    (eq : (set x old v).row = some q) :
    ∀ e ∈ x.data, read (OracleSeries.key e) q.data =
      if e.price.isNone then none else some e := by
  cases old with
  | none =>
    obtain ⟨_, _, g⟩ := set_fresh h
    rw [g] at eq
    cases eq
    have t := (series_accepted h).1
    intro e mem
    have pr : e.price.isNone = false := by
      have q := create_priced t mem
      cases a : e.price <;> simp_all
    rw [pr, if_neg (by decide : false ≠ true)]
    exact (create_read t v.ops.fixOrder _).trans (read_member (test_distinct t) mem)
  | some r => exact (prices (simple ok r rfl) h eq).1

theorem source_set (ok : AtKey x.account x.doc old) (h : (set x old v).code = 0) :
    Origin (x.account,x.doc) (set x old v).row (some (x,v.close)) := by
  obtain ⟨q, eq, well, tm, _⟩ := set_success ok h
  obtain ⟨a,b,c⟩ := current h eq
  rw [eq]
  refine ⟨rfl,tm,a,b,c,?_,?_⟩
  · intro e pr
    refine ⟨fun m => value_origin ok h eq e m pr, fun m => ?_⟩
    have hit := accepted_prices ok h eq e m
    have some : e.price.isNone = false := by cases a : e.price <;> simp_all
    rw [some, if_neg (by decide : false ≠ true)] at hit
    exact ((read_iff well.2.2.2.2.2.2.2.1).mp hit).1
  · intro e m del
    have hit := accepted_prices ok h eq e m
    rw [del] at hit
    exact read_none.mp hit

theorem after_kept (ok : Coherent s) (h : Kept s e) :
    Origin (slot e) ((step s e).rows (slot e)) (recordAt e) := by
  rw [rows_kept h]
  rcases e with ⟨op, u⟩
  cases op with
  | set x => exact source_set (ok _).1 (set_kept h)
  | delete a d =>
    obtain ⟨_, _, _, eq⟩ := remove_applied (delete_kept h)
    simp only [localOp, slot, index, eq, recordAt, Origin]

theorem advance (ok : Coherent s) (base : Origin k (s.rows k) src) (e : Event) :
    Origin k ((step s e).rows k) (revise k s src e) := by
  unfold revise
  split
  · next h => rw [h.1]; exact after_kept ok h.2
  · next h =>
    by_cases he : k = slot e
    · rwa [discarded (fun g => h ⟨he,g⟩)]
    · rwa [(frame he).1]

theorem provenance (ok : Coherent s) (base : Origin k (s.rows k) src) (es : List Event) :
    Origin k ((finish s es).rows k) (latest k s src es) := by
  induction es generalizing s src with
  | nil => exact base
  | cons e es ih => exact ih (coherent ok e) (advance ok base e)

theorem from_empty (ok : Coherent s) (empty : s.rows k = none)
    (live : (finish s es).rows k = some q) :
    ∃ x c, latest k s none es = some (x,c) ∧ From k q x c := by
  have h := provenance ok (src := none) (k := k) (by simp [empty,Origin]) es
  rw [live] at h
  cases eq : latest k s none es with
  | none => rw [eq] at h; exact False.elim h
  | some z => rw [eq] at h; exact ⟨z.1,z.2,rfl,h⟩

end XRPL.OracleOrigin
