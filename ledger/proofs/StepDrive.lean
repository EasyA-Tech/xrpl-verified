import StepCache
import BookStepTrace
import BookStepMarket

/-! Generate callback replies from amount decisions instead of taking
    them from the incoming book observations. -/
namespace XRPL.StepDrive
open BookStep (Call Math Context Offer Next execute take)
open BookStepGate (move here)
open StepPass (Config Item Direction)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2)

structure Job where
  rules : Rules
  ctx : Context
  math : Math
  way : Direction
  target : Nat
  consumed : Call → Bool

def config (j : Job) : Config :=
  ⟨j.way,j.target,j.ctx.book.output.token,enabled j.rules featureMPTokensV2.id⟩

def item (j : Job) (a : Call) : Item := ⟨a,j.consumed a⟩
def process (j : Job) (xs : List Call) :=
  StepPass.run j.math (config j) {} (xs.map (item j))

def response (j : Job) (xs : List Call) (a : Call) :=
  let prior := process j xs
  if prior.more then
    match StepPass.action j.math (config j) prior.total (item j a) with
    | .failed .arithmetic => none
    | .take u => some u.more
    | _ => some false
  else some false

def answer (j : Job) (s : BookStep.State) (o : Offer) : Offer :=
  let reply := match move j.rules j.ctx j.math s o with
    | .enter a => response j s.calls a
    | _ => some false
  {o with callback := reply}

def drive (j : Job) (s : BookStep.State) (o : Offer) :=
  execute j.rules j.ctx j.math s (answer j s o)

def loop (j : Job) (s : BookStep.State) : List Next → List Next
  | [] => []
  | x::xs =>
    let prior := take s x
    match x.tip with
    | none => x::xs
    | some o =>
      let e := drive j prior o
      {x with tip := some (answer j prior o)} :: (if e.more then loop j e.state xs else xs)

def ready (j : Job) (s : BookStep.State) := (process j s.calls).more = true

variable {j : Job} {s : BookStep.State} {o : Offer} {a : Call} {xs : List Call}

theorem more (j : Job) (xs : List Call) (a : Call) :
    process j (xs ++ [a]) = StepPass.step j.math (config j) (process j xs) (item j a) := by
  simp [process,StepPass.run]

theorem start (j : Job) : ready j {} := rfl

theorem unchanged (j : Job) (s : BookStep.State) (o : Offer) :
    move j.rules j.ctx j.math s (answer j s o) = move j.rules j.ctx j.math s o := rfl

theorem return_value (go : move j.rules j.ctx j.math s o = .enter a) :
    (answer j s o).callback = response j s.calls a := by simp [answer,go]

theorem callback (go : move j.rules j.ctx j.math s o = .enter a) :
    (drive j s o).state.calls = s.calls ++ [a] ∧
    (drive j s o).more = (process j (s.calls ++ [a])).more := by
  refine ⟨BookStepGate.call_iff.mpr (BookStepGate.moved.mp ((unchanged j s o).trans go)),?_⟩
  rw [drive,BookStepGate.split_action,unchanged,go,BookStepGate.perform,BookStep.callback,
    return_value go,more,StepPass.step,response]
  cases active : (process j s.calls).more
  · simp [active]
  cases h : StepPass.action j.math (config j) (process j s.calls).total (item j a) with
  | done | take => simp [h,StepPass.advance]
  | failed e =>
    cases e <;> cases flag : enabled j.rules featureMPTokensV2.id <;>
      simp [h,flag,active,StepPass.advance,config,BookStep.exception,BookStep.remove]

theorem no_call (stop : ∀ a, move j.rules j.ctx j.math s o ≠ .enter a) :
    (drive j s o).state.calls = s.calls := by
  apply Eq.symm
  apply Classical.byContradiction
  intro h
  obtain ⟨a,entered⟩ := BookStepGate.callback_iff.mp h
  rw [← BookStepGate.moved,unchanged] at entered
  exact stop _ entered

theorem continue_iff (ok : ready j s) (yes : (drive j s o).more = true) :
    ready j (drive j s o).state := by
  by_cases entered : ∃ a, move j.rules j.ctx j.math s o = .enter a
  · obtain ⟨a,h⟩ := entered
    obtain ⟨e,z⟩ := callback h
    rw [ready,e,← z,yes]
  rw [ready,no_call (fun a h => entered ⟨a,h⟩)]
  exact ok

end XRPL.StepDrive
