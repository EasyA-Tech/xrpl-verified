import FlowAccounting
import StrandBound

/-! Derive the amount contract of the multi-strand loop from actual
    reverse and forward executions in the single-strand semantics. -/
namespace XRPL.FlowStrand
open FlowEngine FlowHistory
open FlowRound (Quote Config Request Market)
open StrandBound (Contracts Fits)

structure Route where
  cfg : Strand.Config
  steps : List Strand.Cache
  ask : Strand.Observe

structure Source where
  quality : Nat → Nat → StrandSelect.Quality
  curve : Nat → Nat → Nat → Option StrandSelectLimit.Curve
  route : Request → Route
  price : Request → BookStep.Amounts → Nat
  near : Request → Nat → Bool

def setup (s : Source) (q : Request) : Strand.Config :=
  {(s.route q).cfg with base := q.view}

def single (s : Source) (q : Request) :=
  Strand.run (setup s q) (s.route q).steps q.maximum q.target (s.route q).ask

def answer (s : Source) (q : Request) : Quote :=
  let a := single s q
  let price := s.price q a.amount
  ⟨a.success,a.amount,a.sandbox.getD q.view,a.permanent,a.used,a.inactive,price,s.near q price⟩

def market (s : Source) : Observe :=
  fun n v => ⟨s.quality n v,s.curve n v,answer s⟩

def Honest (s : Source) := ∀ q, Contracts (setup s q) (s.route q).ask

def Valid (m : Observe) :=
  ∀ q : Request, let a := (m q.serial q.view).quote q
    a.success = true → Fits q.maximum a.amount.pay ∧ a.amount.get ≤ q.target

def Within (t : FlowFinish.Terms) (s : State) :=
  Fits t.maximum s.totals.pay ∧ s.totals.get ≤ t.target

variable {m : Observe} {ops : FlowCleanup.Query} {cfg : Config} {s z : State}
  {f : Fill} {src : Source} {q : Request} {base : Nat} {slots : List Nat}

theorem valid (h : Honest src) : Valid (market src) := by
  intro q a hit
  obtain ⟨a,_,b⟩ := StrandBound.bounds (maximum:=q.maximum) (target:=q.target)
    (steps:=(src.route q).steps) (h q) hit
  exact ⟨a,b⟩

theorem backed (hit : (answer src q).success = true) :
    (single src q).sandbox = some (answer src q).view := by
  have e : (single src q).sandbox = some (Strand.walk (setup src q) (src.route q).steps
      q.maximum q.target (src.route q).ask).sandbox := (StrandResult.published hit).2
  simp [answer,e]

theorem cost (v : Valid m) (hit : selected (prepare cfg m s) = some f) :
    Fits (room cfg.terms s) f.quote.amount.pay ∧
    f.quote.amount.get ≤ remaining cfg.terms s := by
  let c := prepare cfg m s
  obtain ⟨i,ok,rfl⟩ := Option.map_eq_some.mp hit
  have yes := (FlowPriority.selected (c:=c) ok).2.1
  obtain ⟨le,ge⟩ := v (FlowRound.request c i) yes
  exact ⟨le,Nat.le_trans ge (FlowRound.limited c)⟩

theorem paid (v : Valid m) (before : Within cfg.terms s) (h : Step cfg m ops s z) :
    Within cfg.terms z := by
  obtain ⟨_,_,rfl⟩ := h
  simp only [Within,update]
  cases hit : selected (prepare cfg m s) with
  | none => exact before
  | some a =>
    obtain ⟨input,out⟩ := cost v hit
    unfold remaining at out
    obtain ⟨prev,prior⟩ := before
    simp only [total,StepTotal.plus]
    refine ⟨?_,by omega⟩
    intro k eq
    have b := prev k eq
    have le := input (k-s.totals.pay) (by simp [room,eq])
    omega

theorem capped (v : Valid m) (cfg : Config) (ops : FlowCleanup.Query)
    (base : Nat) (slots : List Nat) : Within cfg.terms (execute cfg m ops base slots).state := by
  apply invariant (history cfg m ops 999 (initial base slots)).1
  · exact ⟨fun k _ => Nat.zero_le k,Nat.zero_le _⟩
  exact fun _ _ old h => paid v old h

theorem amounts (h : Honest src) (hit : (run cfg (market src) ops base slots).code = 0) :
    let a := (run cfg (market src) ops base slots).amount
    Fits cfg.terms.maximum a.pay ∧ a.get ≤ cfg.terms.target ∧ StepTotal.valid a := by
  have bounds := capped (valid h) cfg ops base slots
  have safe := (FlowOutcome.ok.mp hit).2.1
  rw [FlowOutcome.commit hit]
  exact ⟨bounds.1,bounds.2,safe⟩

end XRPL.FlowStrand
