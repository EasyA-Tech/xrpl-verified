import StepJoint

/-! Supply computed responses to the AMM candidate first, then to the
    first visible offer and any later steps. All other fields stay fixed. -/
namespace XRPL.StepRoute
open BookStep (Next Offer State take stale amm start finish)
open StepDrive (Job drive answer)
open BookStepMarket (target queries)
open StepJoint (Consistent Good)

def ask (j : Job) (x : Next) :=
  {(take {} x) with ammQueries := queries j.ctx (target j.rules j.ctx x)}

def pool (j : Job) (x : Next) (candidate : Option Offer) :=
  candidate.map (answer j (ask j x))

def market (j : Job) (x : Next) (candidate : Option Offer) :=
  amm j.rules j.ctx j.math (take {} x) (target j.rules j.ctx x) (pool j x candidate)

def feed (j : Job) (x : Next) (xs : List Next) (candidate : Option Offer) :=
  let s := (market j x candidate).state
  match x.tip with
  | none => x::xs
  | some o => {x with tip := some (answer j s o)} :: StepDrive.loop j (drive j s o).state xs

def walk (j : Job) (x : Next) (xs : List Next) (candidate : Option Offer) :=
  BookStep.run j.rules j.ctx j.math (feed j x xs candidate) (pool j x candidate)

variable {j : Job} {x : Next} {o : Offer} {candidate : Option Offer}

theorem queried (j : Job) (x : Next) (candidate : Option Offer) :
    Consistent j (market j x candidate).state.calls ∧
    ((market j x candidate).more = true → Good j (market j x candidate).state) := by
  have begin' : Good j (ask j x) := ⟨.nil,rfl⟩
  cases h : j.ctx.domain.isSome with
  | true =>
    simp only [market,amm,h,if_true]
    exact ⟨.nil,fun _ => ⟨.nil,rfl⟩⟩
  | false =>
    cases candidate with
    | none =>
      simp only [market,pool,Option.map_none,amm,h,Bool.false_eq_true,if_false]
      exact ⟨.nil,fun _ => ⟨.nil,rfl⟩⟩
    | some a =>
      have eq : market j x (some a) = drive j (ask j x) a := by
        simp only [market,pool,amm,h,Bool.false_eq_true,if_false,drive,ask,queries]
        rfl
      rw [eq]
      exact ⟨StepJoint.recorded begin' a,StepJoint.entered begin'⟩

theorem absent (no : x.tip = none) (xs : List Next) :
    walk j x xs candidate = finish (market j x candidate).state := by
  simp only [walk,feed,no,BookStep.run,start,market,target]

theorem stale_eq (j : Job) (x : Next) (s : State) (o : Offer) :
    stale j.rules j.ctx {x with tip := some (answer j s o)} (answer j s o) = stale j.rules j.ctx x o := rfl

theorem skipped (some' : x.tip = some o) (bad : stale j.rules j.ctx x o = true) (xs : List Next) :
    walk j x xs candidate = finish (market j x candidate).state := by
  simp only [walk,feed,some',BookStep.run,start,stale_eq,bad,if_true]
  have target' : target j.rules j.ctx x = x.raw := by simp [target,some',bad]
  rw [market,target']
  rfl

theorem used (some' : x.tip = some o) (good : stale j.rules j.ctx x o = false) (xs : List Next) :
    let p := market j x candidate
    let z := drive j p.state o
    walk j x xs candidate = finish
      (if !p.more then p.state else if z.more then
        BookStep.loop j.rules j.ctx j.math z.state (StepDrive.loop j z.state xs) else z.state) := by
  have target' : target j.rules j.ctx x = some o.quality := by simp [target,some',good]
  simp only [walk,feed,some',BookStep.run,start,stale_eq,good,Bool.false_eq_true,if_false]
  simp only [market,target']
  rfl

theorem consistent (j : Job) (x : Next) (xs : List Next) (candidate : Option Offer) :
    Consistent j (walk j x xs candidate).calls := by
  obtain ⟨prior,go⟩ := queried j x candidate
  cases entry : x.tip with
  | none =>
    rw [absent entry]
    exact prior
  | some o =>
    cases stale' : stale j.rules j.ctx x o with
    | true =>
      rw [skipped entry stale']
      exact prior
    | false =>
      rw [used entry stale']
      cases first : (market j x candidate).more with
      | false => exact prior
      | true =>
        have ok := go first
        cases second : (drive j (market j x candidate).state o).more with
        | false => exact StepJoint.recorded ok o
        | true => exact StepJoint.loop (StepJoint.entered ok second) xs

def strip (o : Offer) := {o with callback := none}

theorem original (j : Job) (s : State) (xs : List Next) :
    ((StepDrive.loop j s xs).filterMap Next.tip).map strip =
      (xs.filterMap Next.tip).map strip := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [StepDrive.loop]
    cases e : x.tip with
    | none => rfl
    | some o =>
      simp only [List.filterMap_cons,e,List.map_cons]
      split
      · rw [ih];rfl
      rfl

theorem listed (j : Job) (x : Next) (xs : List Next) (candidate : Option Offer) :
    (BookStepTrace.listed (feed j x xs candidate) (pool j x candidate)).map strip =
      (BookStepTrace.listed (x::xs) candidate).map strip := by
  have p : (pool j x candidate).toList.map strip = candidate.toList.map strip := by
    cases candidate <;> rfl
  rw [BookStepTrace.listed,BookStepTrace.listed,List.map_append,List.map_append,p,feed]
  cases e : x.tip with
  | none => rfl
  | some o =>
    simp only [List.filterMap_cons,e,List.map_cons,original]
    rfl

end XRPL.StepRoute
