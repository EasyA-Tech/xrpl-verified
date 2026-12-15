import StepDrive

/-! Every recorded call is reached while the amount pass is active.
    The next callback cannot occur after a stop or fatal error. -/
namespace XRPL.StepJoint
open StepDrive (Job drive process ready answer)
open BookStep (State Next Offer execute take)
open BookStepGate (move)

inductive Consistent (j : Job) : List BookStep.Call → Prop
  | nil : Consistent j []
  | next {cs a} : Consistent j cs → (process j cs).more = true → Consistent j (cs ++ [a])

def Good (j : Job) (s : State) := Consistent j s.calls ∧ ready j s

variable {j : Job} {s : State} {cs : List BookStep.Call} {o : Offer} {x : Next}

theorem first (j : Job) : Good j {} := ⟨.nil,rfl⟩

theorem recorded (ok : Good j s) (o : Offer) :
    Consistent j (drive j s o).state.calls := by
  by_cases h : ∃ a, move j.rules j.ctx j.math s o = .enter a
  · obtain ⟨a,h⟩ := h
    rw [(StepDrive.callback h).1]
    exact .next ok.1 ok.2
  rw [StepDrive.no_call (fun a ha => h ⟨a,ha⟩)]
  exact ok.1

theorem entered (ok : Good j s) (yes : (drive j s o).more = true) :
    Good j (drive j s o).state := ⟨recorded ok o,StepDrive.continue_iff ok.2 yes⟩

theorem terminal (ok : Consistent j cs) (stop : (process j cs).more = false) :
    ∃ prev a, cs = prev ++ [a] ∧ (process j prev).more = true ∧
      (StepPass.step j.math (StepDrive.config j) (process j prev) (StepDrive.item j a)).more = false := by
  cases ok with
  | nil => exact (Bool.false_ne_true stop.symm).elim
  | @next prev a _ last => exact ⟨prev,a,rfl,last,by rw [← StepDrive.more];exact stop⟩

theorem loop (ok : Good j s) (xs : List Next) :
    Consistent j (BookStep.loop j.rules j.ctx j.math s (StepDrive.loop j s xs)).calls := by
  induction xs generalizing s with
  | nil => exact ok.1
  | cons x xs ih =>
    rw [StepDrive.loop]
    cases e : x.tip with
    | none =>
      simp only [BookStep.loop,e]
      exact ok.1
    | some o =>
      simp only [BookStep.loop]
      have prior : Good j (take s x) := ok
      let z := drive j (take s x) o
      change Consistent j (if z.more then BookStep.loop j.rules j.ctx j.math z.state
        (if z.more then StepDrive.loop j z.state xs else xs) else z.state).calls
      cases h : z.more with
      | false => exact recorded prior o
      | true => exact ih (entered prior h)


end XRPL.StepJoint
