import FlowHistory

/-! Return codes, successful commit and failure isolation for any
    observations, including timeouts and early addition failures. -/
namespace XRPL.FlowOutcome
open FlowEngine
open FlowFinish (Terms publish Complete)
open FlowRound (Config)

variable {cfg : Config} {m : Observe} {ops : FlowCleanup.Query}
  {base : Nat} {slots : List Nat} {t : Terms} {e : Exit}

theorem accepted : (output t e).code = 0 ↔ e.reason = .finished ∧ Complete t e.state.totals := by
  cases eq : e.reason <;> simp [output,eq,FlowFinish.failure,FlowFinish.ok]

theorem ok : (run cfg m ops base slots).code = 0 ↔
    let z := execute cfg m ops base slots
    z.reason = .finished ∧ Complete cfg.terms z.state.totals := accepted

theorem commit (hit : (run cfg m ops base slots).code = 0) :
    let s := (execute cfg m ops base slots).state
    run cfg m ops base slots = FlowFinish.success s.totals s.ledger.view s.ledger.permanent := by
  obtain ⟨h,yes⟩ := ok.mp hit
  simp only [run,output,h,FlowFinish.amount yes]

theorem sandbox (hit : (run cfg m ops base slots).code = 0) :
    (run cfg m ops base slots).sandbox = some (execute cfg m ops base slots).state.ledger.view := by
  rw [commit hit]
  rfl

theorem published (hit : (run cfg m ops base slots).code = 0) :
    let s := (execute cfg m ops base slots).state
    publish base (run cfg m ops base slots) = ⟨0,s.totals,s.ledger.view,[]⟩ := by
  rw [commit hit]
  rfl

theorem refused (hit : (output t e).code ≠ 0) :
    (output t e).sandbox = none ∧ (output t e).permanent = e.state.ledger.permanent ∧
    ((output t e).code = 101 ∧ (output t e).amount = e.state.totals ∨
     ((output t e).code = 128 ∨ (output t e).code = -193 ∨ (output t e).code = -395) ∧
       (output t e).amount = ⟨0,0⟩) := by
  unfold output at hit ⊢
  cases eq : e.reason <;> simp [eq,FlowFinish.failure] at hit ⊢
  unfold FlowFinish.finish at hit ⊢
  (repeat' split) <;> simp_all [FlowFinish.short,FlowFinish.failure,FlowFinish.success]

theorem rollback (hit : (run cfg m ops base slots).code ≠ 0) :
    let o := publish base (run cfg m ops base slots)
    o.view = base ∧ o.removable = (execute cfg m ops base slots).state.ledger.permanent ∧
      (run cfg m ops base slots).sandbox = none := by
  obtain ⟨a,b,_⟩ := refused (t:=cfg.terms) (e:=execute cfg m ops base slots) hit
  simp only [publish,if_neg hit]
  exact ⟨trivial,b,a⟩

theorem bounded (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) :
    let z := execute cfg m ops base slots
    z.state.passes ≤ 999 ∧ (z.reason = .timeout → z.state.passes = 999 ∧
       running cfg.terms z.state = true) := by
  obtain ⟨_,le,eq,_⟩ := FlowHistory.history cfg m ops 999 (initial base slots)
  exact ⟨le,eq⟩

end XRPL.FlowOutcome
