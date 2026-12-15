import FlowEngine
import FlowPriority

/-! Trace semantics of the bounded loop. Completed passes include cleanup.
    An immediate arithmetic rejection does not contribute a pass. -/
namespace XRPL.FlowHistory
open FlowEngine
open FlowRound (Config stop count)
variable {cfg : Config} {m : Observe} {ops : FlowCleanup.Query}
  {s z : State} {n : Nat} {e : Exit}

def Step (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) (s z : State) :=
  running cfg.terms s = true ∧ overflow s (prepare cfg m s) = false ∧
    z = update ops s (prepare cfg m s)

inductive Path (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) : State → State → Prop
  | same (s) : Path cfg m ops s s
  | next {s u z} : Step cfg m ops s u → Path cfg m ops u z → Path cfg m ops s z

theorem history (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) (n : Nat) (s : State) :
    let e := loop cfg m ops n s
    Path cfg m ops s e.state ∧ e.state.passes ≤ s.passes + n ∧
    (e.reason = .timeout → e.state.passes = s.passes + n ∧ running cfg.terms e.state = true) ∧
    (e.reason = .dry → running cfg.terms e.state = true ∧
      overflow e.state (prepare cfg m e.state) = true) := by
  induction n generalizing s with
  | zero =>
    rw [loop]
    cases h : running cfg.terms s <;> simp [h,Path.same]
  | succ n ih =>
    rw [loop]
    by_cases h : running cfg.terms s = true
    · rw [if_pos h]
      by_cases over : overflow s (prepare cfg m s) = true
      · rw [if_pos over]
        exact ⟨.same _,Nat.le_add_right ..,by simp,fun _ => ⟨h,over⟩⟩
      rw [if_neg over]
      let u := update ops s (prepare cfg m s)
      have a : Step cfg m ops s u := ⟨h,Bool.eq_false_iff.mpr over,rfl⟩
      have one : u.passes = s.passes+1 := rfl
      split
      · exact ⟨.next a (.same _),show u.passes ≤ _ by omega,by simp,by simp⟩
      obtain ⟨path,le,eq,dry⟩ := ih u
      rw [one,Nat.add_right_comm] at le eq
      exact ⟨.next a path,le,eq,dry⟩
    rw [if_neg h]
    exact ⟨.same _,Nat.le_add_right ..,by simp,by simp⟩

theorem invariant {P : State → Prop} (path : Path cfg m ops s z)
    (start : P s) (step : ∀ x y, P x → Step cfg m ops x y → P y) : P z := by
  induction path with
  | same => exact start
  | next h _ ih => exact ih (step _ _ start h)

theorem saved_step (h : Step cfg m ops s z) :
    z.passes = s.passes+1 ∧ s.ledger.permanent ⊆ z.ledger.permanent ∧ z.next ⊆ s.next ∧
    s.saved.Sublist z.saved ∧ s.totals.pay ≤ z.totals.pay ∧ s.totals.get ≤ z.totals.get := by
  obtain ⟨_,_,rfl⟩ := h
  let c := prepare cfg m s
  have a : (FlowRound.result c).next ⊆ c.active := (FlowPriority.next (c:=c)).subset
  have b : c.active ⊆ s.next := StrandSelect.subset (q:=c.market.quality) (l:=cfg.terms.limit) (xs:=s.next)
  simp only [update]
  refine ⟨trivial,?_,List.Subset.trans a b,List.sublist_append_right ..,?_⟩
  · intro k h
    exact FlowCleanup.clean_mem.mpr (Or.inl h)
  simp only [total]
  split <;> simp [StepTotal.plus]

theorem saved (path : Path cfg m ops s z) :
    s.passes ≤ z.passes ∧ s.ledger.permanent ⊆ z.ledger.permanent ∧ z.next ⊆ s.next ∧
    s.saved.Sublist z.saved ∧ s.totals.pay ≤ z.totals.pay ∧ s.totals.get ≤ z.totals.get := by
  induction path with
  | same => simp
  | next step _ ih =>
    obtain ⟨eq,a,b,c,d,e⟩ := saved_step step
    obtain ⟨le,g,h,i,j,k⟩ := ih
    exact ⟨by omega,List.Subset.trans a g,List.Subset.trans h b,c.trans i,Nat.le_trans d j,Nat.le_trans e k⟩

end XRPL.FlowHistory
