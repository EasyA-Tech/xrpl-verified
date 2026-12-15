import ProtocolView

/-! No finalizer-result inputs for a normal-returning protocol walk.
    The additional transactor hook is treated separately. -/
namespace XRPL.ProtocolExact
open ProtocolInputs (Data)
open ProtocolView (overlay model view)
open GuardRoute (Stage applyAt)
open InvariantView (Context Attempt changes inspect)
open InvariantDispatch
open InvariantCommit (Posted)
open InvariantFallback (Candidate)
open InvariantRun (InputViews)

def answer (x : Context) (d : Data) (p : ResetSafety.Input) (s : Stage) (t : Attempt)
    (rc fee : Int) := InvariantView.finalize x (applyAt (overlay x d p) s t rc) rc fee

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate} {s : Stage}
    {t : Attempt} {p : ResetSafety.Input} {rc fee : Int}

theorem total (k : Check) (hk : k ≠ .transaction) :
    (answer x d p s t rc fee k).isSome = true := by
  cases k <;> first | contradiction | rfl

theorem independent (q : Pass) (k : Check) (hk : k ≠ .transaction) :
    answer x d p s {t with remaining := q} rc fee k = answer x d p s t rc fee k := by
  cases k <;> first | contradiction | rfl

theorem footprint (q : Pass) :
    answer x d p s {t with remaining := q} rc fee = answer x d p s t rc fee ↔
    q.finalize .transaction = t.remaining.finalize .transaction := by
  constructor
  · intro h; exact congrFun h .transaction
  intro h
  funext k
  by_cases eq : k = .transaction
  · subst k; exact h
  exact independent q k eq

def All (x : Context) (d : Data) (p : ResetSafety.Input) (s : Stage)
    (t : Attempt) (rc fee : Int) :=
  ∀ k ∈ protocol, answer x d p s t rc fee k = some true

theorem selected_all (h : Posted x (model x d i) a) :
    All x d i.payer (GuardRoute.round x (model x d i)) (view x d i) a.code a.fee := by
  obtain ⟨scope,_,ok⟩ := GuardRoute.selected_pass (u := overlay x d i.payer) (i := i) h
  intro k hk
  exact ok.2.2.2 k ((selected scope k).mpr (.inl ((protocol_iff k).mp hk)))

structure Journal where
  ops : List StateTable.Command
  table : StateTable.Table
  lookups : SHAMap.Key → InvariantCleanup.Facts

def strip (t : Attempt) : Journal := ⟨t.ops,t.table,t.lookups⟩
def attempt (j : Journal) : Attempt :=
  ⟨j.ops,j.table,j.lookups,{entries := 0,finalize := fun k => if k = .transaction then some true else none}⟩

def pass (x : Context) (d : Data) (p : ResetSafety.Input) (s : Stage) (j : Journal)
    (rc fee : Int) : Pass := inspect x (applyAt (overlay x d p) s (attempt j) rc) rc fee

theorem strip_answer (k : Check) (hk : k ∈ protocol) :
    (pass x d p s (strip t) rc fee).finalize k = answer x d p s t rc fee k :=
  independent (t := t) (attempt (strip t)).remaining k ((protocol_iff k).mp hk)

variable {j : Journal} {scope : Scope}

theorem exact_pass : Correct scope (pass x d p s j rc fee) ↔ All x d p s (attempt j) rc fee := by
  constructor
  · intro h k hk
    exact h.2.2.2 k ((selected scope k).mpr (.inl ((protocol_iff k).mp hk)))
  intro h
  refine ⟨rfl,rfl,fun _ _ => ⟨rfl,fun _ _ => rfl⟩,?_⟩
  intro k _
  by_cases eq : k = .transaction
  · subst k; rfl
  exact h k ((protocol_iff k).mpr eq)

theorem total_pass (e : Event) : (observe (pass x d p s j rc fee) e).isSome = true := by
  cases e with
  | finalize k =>
    by_cases eq : k = .transaction
    · subst k; rfl
    exact total (x := x) (d := d) (p := p) (s := s) (t := attempt j) (rc := rc) (fee := fee) k eq
  | _ => rfl

theorem normal_pass :
    (verdict scope (pass x d p s j rc fee)).isSome = true := by
  apply Option.isSome_iff_ne_none.mpr
  intro h
  obtain ⟨e,_,bad⟩ := (throws ..).mp h
  have ok := total_pass (x := x) (d := d) (p := p) (s := s) (j := j) (rc := rc) (fee := fee) e
  rw [bad] at ok
  contradiction

theorem walk (scope : Scope) (x : Context) (d : Data) (p : ResetSafety.Input) (s : Stage)
    (j : Journal) (rc fee : Int) :
    let v := pass x d p s j rc fee
    let trace := calls v (plan scope v.entries)
    trace.filterMap isFinal = order scope ∧
    ∀ k ∈ protocol, trace.filterMap (isVisit k) = List.range (changes x (attempt j)).length := by
  have h := coverage (scope := scope) (p := pass x d p s j rc fee) normal_pass
  refine ⟨h.1,fun k hk => ?_⟩
  rw [h.2 k,if_pos ((selected scope k).mpr (.inl ((protocol_iff k).mp hk)))]
  rfl

theorem enforces (legal : Allowed rc) :
    check scope rc (pass x d p s j rc fee) = rc ↔ All x d p s (attempt j) rc fee :=
  (legal_iff legal).trans exact_pass

theorem accepted_again (h : Posted x (model x d i) a) (scope : Scope) :
    Correct scope (pass x d i.payer (GuardRoute.round x (model x d i)) (strip (view x d i))
      a.code a.fee) := by
  apply exact_pass.mpr
  intro k hk
  exact (strip_answer (t := view x d i) k hk).trans (selected_all h k hk)

end XRPL.ProtocolExact
