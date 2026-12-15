import AMMChecks
import FieldPolicy

/-! Ordered ValidAMM visitor and provenance of its independent last observations. -/
namespace XRPL.AMMTrace
open SHAMap (Key)
open InvariantCleanup (Event target source)
open AMMPool (LP)

structure Fields where
  flags : BitVec 32 := 0
  hasAMM : Bool := false
  account : BitVec 160 := 0
  oldLP : LP := {}
  newLP : LP := {}

abbrev Row := Key × Event × Fields

def project (x : FieldPolicy.Fields) (oldLP newLP : LP) : Fields :=
  {flags := FieldPolicy.flags x.new,
   hasAMM := (FieldPolicy.read x.new 327694).isSome,
   account := BitVec.ofNat 160 ((FieldPolicy.read x.new FixedTable.sfAccount).getD 0),
   oldLP, newLP}

def attach (x : InvariantView.Context) (t : InvariantView.Attempt) (fields : Key → Fields) :
    List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (kc.1,⟨kc.2,t.lookups kc.1⟩,fields kc.1)

theorem aligned (x : InvariantView.Context) (t : InvariantView.Attempt) (fields : Key → Fields) :
    (attach x t fields).map (fun e => e.2.1) = InvariantView.records x t ∧
      ((attach x t fields).map Prod.fst).Nodup := by
  simp only [attach,List.map_map]
  exact ⟨rfl,StateTable.event_unique ..⟩

def amm : Nat := 121

def marked (e : Row) :=
  let tag := target e.2.1
  (tag == 114 && (e.2.2.flags &&& 0x01000000#32) != 0) ||
  (tag == 97 && e.2.2.hasAMM) ||
  (tag == 127 && (e.2.2.flags &&& 0x00000004#32) != 0)

def pool (e : Row) := !e.2.1.edit.deleted && marked e
def live (e : Row) := !e.2.1.edit.deleted && target e.2.1 == amm
def old (e : Row) := !e.2.1.edit.deleted && source e.2.1 == some amm
def deleted (e : Row) := e.2.1.edit.deleted && source e.2.1 == some amm

/-- A single optional row represents both the AMM account and its LP field.
    Deletion similarly sets the flag and its LP field together. -/
structure Acc where
  live : Option Row := none
  old : Option Row := none
  deleted : Option Row := none
  pool : Bool := false

def visit (s : Acc) (e : Row) : Acc :=
  if e.2.1.edit.deleted then
    if source e.2.1 == some amm then {s with deleted := some e} else s
  else
    {s with
     live := if target e.2.1 == amm then some e else s.live
     old := if source e.2.1 == some amm then some e else s.old
     pool := s.pool || marked e}

def last (p : Row → Bool) (rs : List Row) := (rs.filter p).getLast?

def summary (rs : List Row) : Acc :=
  ⟨last live rs,last old rs,last deleted rs,rs.any pool⟩

theorem last_snoc (p : Row → Bool) (rs : List Row) (e : Row) :
    last p (rs ++ [e]) = if p e then some e else last p rs := by
  cases h : p e <;> simp [last,h,List.getLast?_append]

theorem summary_step (rs : List Row) (e : Row) :
    summary (rs ++ [e]) = visit (summary rs) e := by
  cases d : e.2.1.edit.deleted <;> by_cases b : source e.2.1 = some amm <;>
    simp [summary,visit,last_snoc,live,old,deleted,pool,d,b]

theorem scan (rs : List Row) : rs.foldl visit {} = summary rs := by
  have general (xs : List Row) : ∀ ys, xs.foldl visit (summary ys) = summary (ys ++ xs) := by
    induction xs with
    | nil => simp
    | cons e es ih =>
      intro ys
      rw [List.foldl_cons,← summary_step,ih,List.append_assoc,List.singleton_append]
  exact general rs []

variable {rs : List Row} {e : Row} {p : Row → Bool}

theorem last_none : last p rs = none ↔ ∀ x ∈ rs, p x = false := by
  rw [last,List.getLast?_eq_none_iff]
  simp [List.filter_eq_nil_iff]

theorem last_some (hit : last p rs = some e) : e ∈ rs ∧ p e = true := by
  obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp hit
  have yes : e ∈ rs.filter p := by simp [eq]
  exact List.mem_filter.mp yes

theorem last_origin : last p rs = some e ↔
    ∃ xs ys, rs = xs ++ e :: ys ∧ p e = true ∧ ∀ x ∈ ys, p x = false := by
  rw [← List.reverse_reverse rs]
  generalize rs.reverse = ys
  induction ys with
  | nil => simp [last]
  | cons a zs ih =>
    rw [List.reverse_cons]
    constructor
    · rw [last_snoc]
      split
      · intro eq
        cases eq
        exact ⟨zs.reverse,[],rfl,by assumption,by simp⟩
      intro h
      obtain ⟨xs,ys,eq,hit,rest⟩ := ih.mp h
      refine ⟨xs,ys ++ [a],by simp [eq],hit,?_⟩
      intro x hx
      rcases List.mem_append.mp hx with r|r
      · exact rest x r
      rw [List.mem_singleton.mp r]
      exact Bool.eq_false_iff.mpr (by assumption)
    rintro ⟨xs,ys,eq,hit,rest⟩
    have h : ys.filter p = [] := List.getLast?_eq_none_iff.mp (last_none.mpr rest)
    rw [eq,last]
    simp [hit,h,List.getLast?_append]

theorem live_origin (hit : (summary rs).live = some e) :
    e ∈ rs ∧ e.2.1.edit.deleted = false ∧ target e.2.1 = amm := by
  simpa [live] using (last_some (p := live) (rs := rs) hit)

theorem old_origin (hit : (summary rs).old = some e) :
    e ∈ rs ∧ e.2.1.edit.deleted = false ∧ source e.2.1 = some amm := by
  simpa [old] using (last_some (p := old) (rs := rs) hit)

theorem deletion_origin (hit : (summary rs).deleted = some e) :
    e ∈ rs ∧ e.2.1.edit.deleted = true ∧ source e.2.1 = some amm := by
  simpa [deleted] using (last_some (p := deleted) (rs := rs) hit)

theorem marked_iff : marked e = true ↔
    (target e.2.1 = 114 ∧ (e.2.2.flags &&& 0x01000000#32) ≠ 0) ∨
    (target e.2.1 = 97 ∧ e.2.2.hasAMM = true) ∨
    (target e.2.1 = 127 ∧ (e.2.2.flags &&& 0x00000004#32) ≠ 0) := by
  simp [marked,or_assoc]

theorem pool_origin : (summary rs).pool = true ↔
    ∃ x ∈ rs, x.2.1.edit.deleted = false ∧ marked x = true := by
  simp [summary,pool]

theorem pool_clear : (summary rs).pool = false ↔
    ∀ x ∈ rs, x.2.1.edit.deleted = false → marked x = false := by
  simp [← Bool.not_eq_true,pool_origin]

theorem deleted_only (gone : e.2.1.edit.deleted = true) (s : Acc) :
    (visit s e).old = s.old ∧ (visit s e).live = s.live ∧ (visit s e).pool = s.pool := by
  simp [visit,gone]
  split <;> simp

end XRPL.AMMTrace
