import PoolShape
import FlowEngine

/-! Check pool consumption evidence on the saved fills of the integral
    engine. The engine stores newest first. One fill can consume several
    offers under the same iteration number. -/
namespace XRPL.PoolCounter
open PoolFlow
open PoolOffer (Pair Offer)
open FlowEngine (Fill State)

structure Use where
  pool : Pool
  facts : Facts
  balances : Pair
  book : Option Nat
  amount : Pair

abbrev Evidence := Fill → List Use

def legal (c : Context) (u : Use) :=
  ∃ o, PoolFlow.get u.pool c u.facts u.balances u.book = some (some o) ∧
    PoolOffer.consume o u.amount = some (true,true)

def beginAt (c : Context) (f : Fill) : Context :=
  clear {c with multi := f.request.multi}

def steps (c : Context) : List Use → Context
  | [] => c
  | _ :: us => steps (mark c) us

def next (w : Evidence) (c : Context) (f : Fill) :=
  update (steps (beginAt c f) (w f))

def replay (w : Evidence) (start : Context) (xs : List Fill) :=
  xs.foldr (fun f c => next w c f) start

def Valid (w : Evidence) (start : Context) : List Fill → Prop
  | [] => True
  | f :: fs => Valid w start fs ∧
      ∀ u ∈ w f, legal (beginAt (replay w start fs) f) u

def count (w : Evidence) (xs : List Fill) := (xs.filter (fun f => !(w f).isEmpty)).length

variable {w : Evidence} {c : Context} {f : Fill} {fs : List Fill}

theorem permitted {u : Use} (h : legal c u) : c.iters < 30 := by
  obtain ⟨_,a,b⟩ := h
  exact (PoolShape.on_consumption a b).1

theorem marked (c : Context) (us : List Use) : steps (mark c) us = mark c := by
  induction us with
  | nil => rfl
  | cons u us ih => exact ih

theorem once (w : Evidence) (c : Context) (f : Fill) :
    next w c f = ⟨c.account,f.request.multi,false,
      if (w f).isEmpty then c.iters else (c.iters+1) % 65536⟩ := by
  unfold next
  cases w f with
  | nil => rfl
  | cons u us => rw [steps,marked];rfl

theorem no_leak (w : Evidence) (c : Context) (f : Fill) (prior : List Use) :
    next w (steps c prior) f = next w c f := by
  cases prior with
  | nil => rfl
  | cons u us => rw [steps,marked];rfl

theorem invariant (v : Valid w c fs) (hi : c.iters ≤ 30) :
    let z := replay w c fs
    z.account = c.account ∧ z.iters = c.iters + count w fs ∧ z.iters ≤ 30 := by
  induction fs with
  | nil => simp [replay,count,hi]
  | cons f fs ih =>
    obtain ⟨id,eq,bound⟩ := ih v.1
    have step : replay w c (f::fs) = next w (replay w c fs) f := rfl
    rw [step,once]
    cases h : w f with
    | nil => simp [h,id,eq,count] at *;exact bound
    | cons u us =>
      have small : (replay w c fs).iters < 30 :=
        permitted (c:=beginAt (replay w c fs) f) (v.2 u (by rw [h]; exact List.mem_cons_self))
      simp [count,h,id,Nat.mod_eq_of_lt (show (replay w c fs).iters + 1 < 65536 by omega)]
      unfold count at eq
      omega

theorem overflow (s : State) (r : FlowRound.Context) (cfg : FlowRound.Config)
    (m : FlowEngine.Observe) (ops : FlowCleanup.Query) (n : Nat)
    (run : FlowEngine.running cfg.terms s = true) (p : FlowEngine.prepare cfg m s = r)
    (bad : FlowEngine.overflow s r = true) :
    (FlowEngine.loop cfg m ops (n+1) s).state.saved = s.saved := by
  simp [FlowEngine.loop,run,p,bad]

theorem advance (w : Evidence) (c : Context) (s : State) (r : FlowRound.Context)
    (ops : FlowCleanup.Query) :
    replay w c (FlowEngine.update ops s r).saved =
      match FlowEngine.selected r with
      | none => replay w c s.saved
      | some a => next w (replay w c s.saved) a := by
  cases h : FlowEngine.selected r <;> simp [FlowEngine.update,h,replay]

theorem payment (w : Evidence) (cfg : FlowRound.Config) (m : FlowEngine.Observe)
    (ops : FlowCleanup.Query) (base account : Nat) (slots : List Nat)
    (v : Valid w ⟨account,decide (1 < slots.length),false,0⟩
      (FlowEngine.execute cfg m ops base slots).state.saved) :
    count w (FlowEngine.execute cfg m ops base slots).state.saved ≤ 30 := by
  obtain ⟨_,eq,bound⟩ := invariant v (Nat.zero_le _)
  simp only [Nat.zero_add] at eq
  exact eq ▸ bound

end XRPL.PoolCounter
