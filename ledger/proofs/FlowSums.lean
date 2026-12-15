import FlowCap

/-! Equivalence to the sorted, checked aggregate on the saved amounts. -/
namespace XRPL.FlowSums
open FlowEngine FlowAccounting
open StepTotal (sum valid sorted fits)
open FlowRound (Config)
variable {cfg : Config} {m : Observe} {ops : FlowCleanup.Query}
  {s : State} {slots : List Nat}

def checked (fs : List Fill) : Option BookStep.Amounts :=
  do
    let out ← sum (fs.map (fun a => a.quote.amount.get)).mergeSort
    let inp ← sum (fs.map (fun a => a.quote.amount.pay)).mergeSort
    return ⟨inp,out⟩

def Small (fs : List Fill) := ∀ f ∈ fs, valid f.quote.amount

theorem fold {fs : List Fill} (small : Small fs) :
    checked fs =
      if (tally fs).get ≥ 2^63 ∨ (tally fs).pay ≥ 2^63 then none else some (tally fs) := by
  have p : ∀ n ∈ fs.map (fun a => a.quote.amount.pay), fits n := by
    intro n h
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp h
    exact (small f mem).1
  have g : ∀ n ∈ fs.map (fun a => a.quote.amount.get), fits n := by
    intro n h
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp h
    exact (small f mem).2
  rw [checked,sorted _ g,sorted _ p]
  simp only [tally]
  (repeat' split) <;> first | rfl | omega

theorem accumulated (h : Ledger cfg m slots s) (small : Small s.saved) :
    checked s.saved = if s.totals.pay ≥ 2^63 then none else some s.totals := by
  have ok := h.output
  rw [fold small,← h.totals]
  simp [Nat.not_le_of_gt ok]

theorem funded (h : Ledger cfg m slots s) (small : Small s.saved)
    (max : cfg.terms.maximum.isSome) : checked s.saved = some s.totals := by
  rw [accumulated h small,if_neg (Nat.not_le_of_gt (h.input max))]

theorem unrestricted (h : Ledger cfg m slots s) (small : Small s.saved)
    (bad : checked s.saved = none) :
    cfg.terms.maximum = none ∧ 2^63 ≤ s.totals.pay ∧
    output cfg.terms ⟨.finished,s⟩ = FlowFinish.failure 128 s.ledger.permanent := by
  have no : cfg.terms.maximum.isSome = false := by
    cases e : cfg.terms.maximum with
    | none => rfl
    | some n =>
      rw [funded h small (by simp [e])] at bad
      contradiction
  rw [accumulated h small] at bad
  split at bad
  · next high =>
    refine ⟨by simpa using no,high,?_⟩
    simp [output,FlowFinish.finish,high]
  contradiction

theorem executed (base : Nat) (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) (slots : List Nat)
    (bounded : ∀ q : FlowRound.Request,
      let a := (m q.serial q.view).quote q
      a.success = true → valid a.amount) :
    Small (execute cfg m ops base slots).state.saved := by
  intro f h
  obtain ⟨_,yes,_,eq,_⟩ := (accounts cfg m ops base slots).fills f h
  rw [eq] at yes ⊢
  exact bounded _ yes

end XRPL.FlowSums
