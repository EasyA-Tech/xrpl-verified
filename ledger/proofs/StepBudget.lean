import StepProof
import BookStepWalk

/-! Replacing a callback result preserves every stream observation.
    Hence the shared step-counter bound applies to computed callbacks. -/
namespace XRPL.StepBudget
open BookStep (Next State Offer)
open BookStepWalk (Chain Observation)
open StepDrive (Job answer)
open StepRoute (feed walk pool)
open BookStepStream (completed next)

variable {j : Job} {x : Next} {xs : List Next} {candidate : Option Offer}
  {n limit : Nat} {b : Stream.Book} {o : Offer}

theorem reply (j : Job) (s : State) (old : Observation j.rules b limit n x)
    (yes : x.tip = some o) :
    Observation j.rules b limit n {x with tip := some (answer j s o)} := by
  obtain ⟨tips,f,h⟩ := old
  refine ⟨tips,{f with callback := (answer j s o).callback},?_⟩
  unfold completed at h ⊢
  split at h
  · next ok =>
    rw [if_pos ok]
    obtain rfl := Option.some.inj h
    unfold next at yes ⊢
    obtain ⟨t,read,here⟩ := Option.bind_eq_some.mp yes
    obtain ⟨e,row,rfl⟩ := Option.map_eq_some.mp here
    rw [read,Option.some_bind,row]
    rfl
  contradiction

theorem loop (s : State) (obs : Chain j.rules b limit n xs) :
    Chain j.rules b limit n (StepDrive.loop j s xs) := by
  induction xs generalizing s n with
  | nil => trivial
  | cons x xs ih =>
    rw [StepDrive.loop]
    cases e : x.tip with
    | none => exact obs
    | some o =>
      rw [Chain] at obs
      refine ⟨reply j (BookStep.take s x) obs.1 e,?_⟩
      split
      · exact ih _ obs.2
      exact obs.2

theorem updated (obs : Chain j.rules b limit n (x::xs)) :
    Chain j.rules b limit n (feed j x xs candidate) := by
  rw [feed]
  cases e : x.tip with
  | none => exact obs
  | some o =>
    rw [Chain] at obs
    exact ⟨reply _ _ obs.1 e,loop _ obs.2⟩

theorem keyless (none' : ∀ o ∈ candidate, o.key = none) :
    ∀ o ∈ pool j x candidate, o.key = none := by
  intro o h
  obtain ⟨a,old,rfl⟩ := Option.map_eq_some.mp h
  exact none' a old

theorem counted (none' : ∀ o ∈ candidate, o.key = none) (obs : Chain j.rules b limit 0 (x::xs)) :
    BookStepWalk.Bound limit (walk j x xs candidate) :=
  BookStepWalk.counted (keyless none') (updated obs)

theorem selected (cap : StepTotal.fits j.target) (none' : ∀ o ∈ candidate, o.key = none)
    (obs : Chain j.rules b limit 0 (x::xs))
    {a : BookStep.Call} {i : Nat} (hit : a ∈ (StepProof.amounts j x xs candidate).taken)
    (key : a.key = some i) :
    ∃ prior tips f t e, (Stream.run j.rules b prior limit tips).tip = some t ∧
      t.index = i ∧ t.entry = some e ∧ StreamFilter.Eligible j.rules b t.quality e ∧
      BookStep.allowed j.rules j.ctx (BookStepStream.offer f t e) = true ∧
      StepPolicy.checkQuality j.ctx.policy t.quality = true ∧
      (walk j x xs candidate).current = some t.quality := by
  have seq := (StepProof.booked cap x xs candidate).2.2.2
  have mem := seq.subset (List.mem_map_of_mem (f := StepLedger.project) (List.mem_reverse.mpr hit))
  obtain ⟨z,got,eq⟩ := List.mem_map.mp mem
  exact BookStepWalk.source (keyless none') (updated obs) got ((Prod.mk.inj eq).1.trans key)

end XRPL.StepBudget
