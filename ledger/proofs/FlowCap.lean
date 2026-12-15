import FlowStrand

/-! Early checked-sum overflow is unreachable if strand amounts respect
    remaining capacity and the supplied limits fit signed 64-bit amounts.
    With no input cap, the final input sum can still overflow. -/
namespace XRPL.FlowCap
open FlowEngine FlowHistory FlowStrand
open FlowRound (Config)
open FlowFinish (Terms)
open StepTotal (fits)
variable {cfg : Config} {s : State} {m : Observe} {ops : FlowCleanup.Query}
  {base : Nat} {slots : List Nat}

def Representable (t : Terms) := fits t.target ∧ ∀ n, t.maximum = some n → fits n

theorem safe (v : Valid m) (cap : Representable cfg.terms) (before : Within cfg.terms s) :
    overflow s (prepare cfg m s) = false := by
  let c := prepare cfg m s
  unfold overflow
  cases eq : selected (prepare cfg m s) with
  | none => rfl
  | some f =>
    obtain ⟨left,right⟩ := cost v eq
    obtain ⟨a,b⟩ := before
    obtain ⟨g,p⟩ := cap
    unfold fits at g p
    unfold remaining at right
    simp only [total,StepTotal.plus,Option.isSome_some,Bool.true_and,Bool.or_eq_false_iff,
      Bool.and_eq_false_imp,decide_eq_false_iff_not]
    refine ⟨by omega,?_⟩
    intro yes
    obtain ⟨n,h⟩ := Option.isSome_iff_exists.mp (show cfg.terms.maximum.isSome = true from yes)
    have one := a n h
    have two := left (n - s.totals.pay) (by simp [room,h])
    have three := p n h
    omega

theorem end_reason (v : Valid m) (cap : Representable cfg.terms) (ops : FlowCleanup.Query)
    (base : Nat) (slots : List Nat) : (execute cfg m ops base slots).reason ≠ .dry := by
  intro err
  obtain ⟨_,_,_,h⟩ := history cfg m ops 999 (initial base slots)
  exact Bool.false_ne_true ((safe v cap (capped v cfg ops base slots)).symm.trans (h err).2)

theorem final_sum (v : Valid m) (cap : Representable cfg.terms)
    (funded : cfg.terms.maximum.isSome)
    (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) :
    let s := (execute cfg m ops base slots).state
    StepTotal.valid s.totals ∧ s.totals.get ≤ cfg.terms.target ∧
      (execute cfg m ops base slots).reason ≠ .dry := by
  have h := FlowAccounting.accounts cfg m ops base slots
  exact ⟨⟨h.input funded,h.output⟩,(capped v cfg ops base slots).2,end_reason v cap ops base slots⟩

theorem exception_excluded (v : Valid m) (cfg : Config) (ops : FlowCleanup.Query)
    (base : Nat) (slots : List Nat) : (run cfg m ops base slots).code ≠ -193 := by
  have bound := (capped v cfg ops base slots).2
  unfold run output
  split
  · simp [FlowFinish.failure]
  · simp [FlowFinish.failure]
  rw [FlowFinish.finish]
  split
  · simp [FlowFinish.failure]
  rw [if_neg (Nat.not_lt_of_ge bound)]
  (repeat' split) <;> simp [FlowFinish.short,FlowFinish.failure,FlowFinish.success]

end XRPL.FlowCap
