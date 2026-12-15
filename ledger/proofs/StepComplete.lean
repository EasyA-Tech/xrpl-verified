import StepSample
import StepBudget

/-! The two successive observations in the worked example really do
    form a chain, for either direction of traversal. -/
namespace XRPL.StepComplete
open StepSample

set_option maxRecDepth 8192
theorem chain : BookStepWalk.Chain rules market 1000 0 [x,y] :=
  ⟨⟨[tip 1 12 30],facts,rfl⟩,⟨[tip 2 13 70],facts,rfl⟩,trivial⟩

theorem allowance (d : StepPass.Direction) :
    BookStepWalk.Bound 1000 (StepRoute.walk (job d) x [y] none) :=
  StepBudget.counted (by simp) chain

theorem counted : BookStepWalk.used (StepRoute.walk (job .reverse) x [y] none) = 2 ∧
    BookStepWalk.used (StepRoute.walk (job (.forward ⟨47,47⟩)) x [y] none) = 2 := by
  simp only [BookStepWalk.used,reverse_calls,forward_calls]
  exact ⟨rfl,rfl⟩

def gross (s : StepPass.State) := ((summary s).map (fun z => z.2.2.2)).sum
theorem fees : gross rev = rev.total.get + 5 ∧ gross fwd = fwd.total.get + 5 := by
  rw [gross,gross,forward.2.2.2,forward.1,reverse.2.2.2,reverse.1]
  exact ⟨rfl,rfl⟩

end XRPL.StepComplete
