import StepTotal

/-! revImp and fwdImp callback decisions for representable,
    nonnegative integral input and output. Consumption succeeds.
    Arithmetic observations for the existing limit helpers are explicit. -/
namespace XRPL.StepPass
open BookStep (Math Amounts Call limitStepIn limitStepOut)
open StepTotal (plus tally)

inductive Direction
  | reverse
  | forward (cache : Amounts)
  deriving Repr, DecidableEq

structure Config where
  direction : Direction
  target : Nat
  tokenOut : Bool
  skipOverflow : Bool
  deriving Repr, DecidableEq

structure Item where
  call : Call
  fullyConsumed : Bool
  deriving Repr, DecidableEq

structure Use where
  adjusted : Call
  more : Bool
  corrected : Bool := false
  deriving Repr, DecidableEq

inductive Reason
  | arithmetic
  | dry
  | negativeCorrection
  deriving Repr, DecidableEq

inductive Action
  | done
  | failed (why : Reason)
  | take (value : Use)
  deriving Repr, DecidableEq

def measure : Direction → Amounts → Nat
  | .reverse,a => a.get
  | .forward _,a => a.pay

def remaining (c : Config) (x : Amounts) := c.target - measure c.direction x

def bounded (x : Amounts) := decide (x.pay < 2^63 ∧ x.get < 2^63)

def reverse (m : Math) (token : Bool) (x : Amounts) (left : Nat) (a : Item) : Action :=
  if a.call.step.get ≤ left then
    if bounded (plus x a.call.step) then .take ⟨a.call,!a.call.limited,false⟩
    else .failed .dry
  else match limitStepOut m token a.call left with
    | none => .failed .arithmetic
    | some z =>
      if bounded (plus x z.step) then .take ⟨z,a.fullyConsumed,false⟩ else .failed .dry

def correct (m : Math) (token : Bool) (x cache : Amounts) (left : Nat) (a : Item)
    (p : Use) : Action :=
  let next := plus x p.adjusted.step
  if !bounded next then .failed .dry else
  if cache.get < next.get ∧ next.pay ≤ cache.pay then
    if x.get > cache.get then .failed .negativeCorrection else
    let rem := cache.get - x.get
    match limitStepOut m token a.call rem with
    | none => .failed .arithmetic
    | some z =>
      if z.step.pay = left then
        .take ⟨{z with step := ⟨left,rem⟩},p.more,true⟩
      else .take p
  else .take p

def forward (m : Math) (token : Bool) (x cache : Amounts) (left : Nat) (a : Item) : Action :=
  if a.call.step.pay ≤ left then
    correct m token x cache left a ⟨a.call,!a.call.limited || a.fullyConsumed,false⟩
  else match limitStepIn m token a.call left with
    | none => .failed .arithmetic
    | some z => correct m token x cache left a ⟨z,a.fullyConsumed,false⟩

def action (m : Math) (c : Config) (x : Amounts) (a : Item) : Action :=
  let left := remaining c x
  if left = 0 then .done else
  match c.direction with
  | .reverse => reverse m c.tokenOut x left a
  | .forward cache => forward m c.tokenOut x cache left a

structure State where
  taken : List Call := []
  total : Amounts := ⟨0,0⟩
  skipped : List (Option Nat) := []
  more : Bool := true
  error : Option Reason := none
  deriving Repr, DecidableEq

def advance (c : Config) (s : State) (a : Item) : Action → State
  | .done => {s with more := false}
  | .failed e =>
    if e = .arithmetic ∧ c.skipOverflow then {s with skipped := a.call.key::s.skipped}
    else {s with more := false,error := some e}
  | .take u =>
    {s with taken := u.adjusted::s.taken, total := plus s.total u.adjusted.step, more := u.more}

def step (m : Math) (c : Config) (s : State) (a : Item) :=
  if s.more then advance c s a (action m c s.total a) else s

def run (m : Math) (c : Config) (s : State) (xs : List Item) := xs.foldl (step m c) s

theorem empty (m : Math) (c : Config) (s : State) : run m c s [] = s := rfl

theorem halted (m : Math) (c : Config) (xs : List Item) {s : State} (stop : s.more = false) :
    run m c s xs = s := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa only [run,List.foldl_cons,step,stop,Bool.false_eq_true,if_false] using ih

end XRPL.StepPass
