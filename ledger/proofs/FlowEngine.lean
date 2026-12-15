import FlowRound
import FlowCleanup

/-! Multi-strand loop with integral input and output. Serials start at one.
    Natural subtraction clips a negative remainder to zero for the loop guard.
    Final tests compare the unsaturated totals. -/
namespace XRPL.FlowEngine
open FlowRound (Config Request Market Quote Context)
open FlowFinish (Terms)
open BookStep (Amounts)

abbrev Observe := Nat → Nat → Market

structure Fill where
  request : Request
  quote : Quote
  deriving Repr, DecidableEq

structure State where
  ledger : FlowCleanup.Result
  next : List Nat
  passes : Nat := 0
  considered : Nat := 0
  totals : Amounts := ⟨0,0⟩
  saved : List Fill := []
  deriving Repr, DecidableEq

def initial (base : Nat) (slots : List Nat) : State := ⟨⟨base,[]⟩,slots,0,0,⟨0,0⟩,[]⟩

def normalize (x : Option Int) : Option Nat :=
  x.bind (fun n => if n < 0 then none else some n.toNat)

def remaining (t : Terms) (s : State) := t.target - s.totals.get
def room (t : Terms) (s : State) := t.maximum.map (· - s.totals.pay)
def running (t : Terms) (s : State) :=
  decide (0 < remaining t s) && (room t s != some 0)

def prepare (cfg : Config) (m : Observe) (s : State) : Context :=
  FlowRound.prepare cfg (m (s.passes+1) s.ledger.view) (s.passes+1) s.ledger.view
    (room cfg.terms s) (remaining cfg.terms s) s.considered s.next

def selected (c : Context) : Option Fill :=
  (FlowRound.result c).best.map (fun i => ⟨FlowRound.request c i,FlowRound.response c i⟩)

def total (s : State) (x : Option Fill) :=
  match x with
  | none => s.totals
  | some f => StepTotal.plus s.totals f.quote.amount

def overflow (s : State) (c : Context) :=
  let a := total s (selected c)
  (selected c).isSome && (decide (2^63 ≤ a.get) ||
    (c.cfg.terms.maximum.isSome && decide (2^63 ≤ a.pay)))

def applyView (s : State) (x : Option Fill) :=
  match x with
  | none => s.ledger.view
  | some f => f.quote.view

def update (ops : FlowCleanup.Query) (s : State) (c : Context) : State :=
  let x := selected c
  let funds := !s.saved.isEmpty && c.cfg.fix35
  let ledger := FlowCleanup.clean ops funds ⟨applyView s x,s.ledger.permanent⟩ (FlowRound.removed c)
  ⟨ledger,(FlowRound.result c).next,s.passes+1,FlowRound.count c,
    total s x,x.toList ++ s.saved⟩

inductive Reason
  | finished | dry | timeout
  deriving Repr, DecidableEq

structure Exit where
  reason : Reason
  state : State
  deriving Repr, DecidableEq

def loop (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) : Nat → State → Exit
  | 0,s => ⟨if running cfg.terms s then .timeout else .finished,s⟩
  | n+1,s =>
    if running cfg.terms s then
      let c := prepare cfg m s
      if overflow s c then ⟨.dry,s⟩
      else
        let z := update ops s c
        if FlowRound.stop c then ⟨.finished,z⟩ else loop cfg m ops n z
    else ⟨.finished,s⟩

def output (t : Terms) (z : Exit) : FlowFinish.Result :=
  match z.reason with
  | .timeout => FlowFinish.failure (-395) z.state.ledger.permanent
  | .dry => FlowFinish.failure 128 z.state.ledger.permanent
  | .finished => FlowFinish.finish t z.state.totals z.state.ledger.view z.state.ledger.permanent

def execute (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) :=
  loop cfg m ops 999 (initial base slots)

def run (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) :=
  output cfg.terms (execute cfg m ops base slots)

theorem running_iff {t : Terms} {s : State} :
    running t s = true ↔ s.totals.get < t.target ∧ ∀ n, t.maximum = some n → s.totals.pay < n := by
  cases eq : t.maximum <;> simp [running,room,remaining,eq,Nat.sub_pos_iff_lt] <;> omega

theorem present {m : Option Int} {n : Nat} :
    normalize m = some n ↔ m = some (Int.ofNat n) := by
  cases m with
  | none => simp [normalize]
  | some z =>
    simp only [normalize,Option.some_bind]
    split <;> simp <;> omega

end XRPL.FlowEngine
