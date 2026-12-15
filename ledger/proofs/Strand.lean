import BookStep

/-! Single-strand flow over typed nonnegative amounts. Sandbox identifiers
    refer to observations of mutable views, with a common initial base. -/
namespace XRPL.Strand
open BookStep (Amounts)

structure Config where
  xrpIn : Bool := false
  xrpOut : Bool := false
  debug : Bool := false
  base : Nat := 0
  deriving Repr, DecidableEq

structure Cache where
  amount : Option Amounts := none
  used : Nat := 0
  inactive : Bool := false
  deriving Repr, DecidableEq

inductive Dir
  | reverse | forward | valid
  deriving Repr, DecidableEq

structure Request where
  index : Nat
  dir : Dir
  amount : Nat
  sandbox : Nat
  funds : Nat
  prior : Cache
  serial : Nat
  deriving Repr, DecidableEq

structure Reply where
  amount : Amounts
  cache : Cache
  sandbox : Nat
  funds : Nat
  permanent : List Nat := []
  flow : Option Int := none
  overflow : Bool := false
  valid : Bool := true
  deriving Repr, DecidableEq

abbrev Observe := Request → Reply

inductive Failure
  | empty | direct | dryReverse | dryInput | inputMismatch
  | dryRetry | retryMismatch | dryForward | forwardMismatch
  | flow (code : Int) | overflow | absentCache
  deriving Repr, DecidableEq

structure State where
  steps : List Cache
  sandbox : Nat
  funds : Nat
  permanent : List Nat := []
  trace : List Request := []
  reason : Option Failure := none
  limit : Option (Nat × Nat) := none
  amount : Amounts := ⟨0,0⟩
  valid : Bool := true
  deriving Repr, DecidableEq

structure Result where
  success : Bool
  amount : Amounts
  sandbox : Option Nat
  permanent : List Nat
  used : Nat
  inactive : Bool
  overflow : Bool
  trace : List Request
  steps : List Cache
  reason : Option Failure
  limit : Option (Nat × Nat)
  deriving Repr, DecidableEq

def direct (cfg : Config) (steps : List Cache) :=
  cfg.xrpIn && cfg.xrpOut && steps.length == 2

def init (cfg : Config) (steps : List Cache) : State :=
  {steps,sandbox := cfg.base,funds := cfg.base}

def failed (s : State) (reason : Failure) := {s with reason := some reason}

def ask (s : State) (i : Nat) (dir : Dir) (amount : Nat) : Request :=
  ⟨i,dir,amount,s.sandbox,s.funds,s.steps[i]?.getD {},s.trace.length⟩

def failure (x : Reply) : Option Failure :=
  if x.overflow then some .overflow else x.flow.map Failure.flow

def invoke (f : Observe) (s : State) (i : Nat) (dir : Dir) (amount : Nat) :=
  let req := ask s i dir amount
  let x := f req
  {s with steps := s.steps.set i x.cache
          sandbox := x.sandbox
          funds := x.funds
          trace := s.trace ++ [req]
          permanent := if dir = Dir.valid then s.permanent else s.permanent ++ x.permanent
          reason := failure x
          amount := x.amount
          valid := x.valid}

def require (s : State) (dry mismatch : Failure) (ok : Bool) :=
  if s.reason.isSome then s else
  if s.amount.get = 0 then failed s dry else
  if !ok then failed s mismatch else s

def limited (s : State) (i : Nat) :=
  {s with limit := some (i,s.amount.get)}

def inputLimit (cfg : Config) (f : Observe) (s : State) (cap : Nat) :=
  let z := limited (invoke f {s with sandbox := cfg.base} 0 .forward cap) 0
  require z .dryInput .inputMismatch (z.amount.pay == cap)

def retry (cfg : Config) (f : Observe) (s : State) (i : Nat) :=
  let reset := {s with sandbox := cfg.base,funds := cfg.base}
  let z := limited (invoke f reset i .reverse s.amount.get) i
  require z .dryRetry .retryMismatch (z.amount.get == s.amount.get)

def adjust (cfg : Config) (f : Observe) (maximum : Option Nat)
    (s : State) (i target : Nat) :=
  if s.reason.isSome then s else
  if s.amount.get = 0 then failed s .dryReverse else
  if i = 0 ∧ maximum.any (· < s.amount.pay) then inputLimit cfg f s (maximum.getD 0) else
  if s.amount.get ≠ target then retry cfg f s i else s

def reverseStep (cfg : Config) (f : Observe) (maximum : Option Nat)
    (s : State) (i target : Nat) :=
  adjust cfg f maximum (invoke f s i .reverse target) i target

def descend (cfg : Config) (f : Observe) (maximum : Option Nat) :
    Nat → State → Nat → State
  | 0,s,_ => s
  | i+1,s,target =>
    let z := reverseStep cfg f maximum s i target
    if z.reason.isSome then z else descend cfg f maximum i z z.amount.pay

def forwardStep (f : Observe) (s : State) (i budget : Nat) :=
  let z := invoke f s i .forward budget
  require z .dryForward .forwardMismatch (z.amount.pay == budget)

def ascend (f : Observe) : Nat → State → Nat → Nat → State
  | 0,s,_,_ => s
  | n+1,s,i,budget =>
    let z := forwardStep f s i budget
    if z.reason.isSome then z else ascend f n z (i+1) z.amount.get

def resume (f : Observe) (size : Nat) (s : State) :=
  if s.reason.isSome then s else
  match s.limit with
  | none => s
  | some (i,budget) => ascend f (size - (i+1)) s (i+1) budget

def walk (cfg : Config) (steps : List Cache) (maximum : Option Nat) (target : Nat) (f : Observe) :=
  let s := init cfg steps
  if steps.isEmpty then failed s .empty else
  if direct cfg steps then failed s .direct else
  resume f steps.length (descend cfg f maximum steps.length s target)

def endpoints (steps : List Cache) : Option Amounts := do
  let first ← steps.head?
  let last ← steps.getLast?
  let a ← first.amount
  let z ← last.amount
  return ⟨a.pay,z.get⟩

def verify (f : Observe) : Nat → State → Nat → Nat → State
  | 0,s,_,_ => s
  | n+1,s,i,budget =>
    let z := invoke f s i .valid budget
    if z.reason.isSome || !z.valid then z else verify f n z (i+1) z.amount.get

def debug (cfg : Config) (f : Observe) (s : State) (pay : Nat) :=
  if cfg.debug then
    let z := verify f s.steps.length {s with sandbox := cfg.base,funds := cfg.base} 0 pay
    {z with sandbox := s.sandbox,funds := s.funds}
  else s

def used (steps : List Cache) := (steps.map Cache.used).sum % (2^32)

def result (s : State) (a : Amounts) : Result :=
  ⟨s.reason.isNone,if s.reason.isNone then a else ⟨0,0⟩,
   if s.reason.isNone then some s.sandbox else none,(BookStep.distinct s.permanent).mergeSort,
   used s.steps,s.steps.any Cache.inactive,s.reason == some .overflow,
   s.trace,s.steps,s.reason,s.limit⟩

def finish (cfg : Config) (f : Observe) (s : State) :=
  if s.reason.isSome then result s ⟨0,0⟩ else
  match endpoints s.steps with
  | none => result (failed s .absentCache) ⟨0,0⟩
  | some a => result (debug cfg f s a.pay) a

def run (cfg : Config) (steps : List Cache) (maximum : Option Nat)
    (target : Nat) (observe : Observe) : Result :=
  finish cfg observe (walk cfg steps maximum target observe)

theorem direct_iff {cfg : Config} {steps : List Cache} : direct cfg steps = true ↔
    cfg.xrpIn = true ∧ cfg.xrpOut = true ∧ steps.length = 2 := by
  simp [direct,and_assoc]

end XRPL.Strand
