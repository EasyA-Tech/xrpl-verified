import OracleCheck
import GateDispatch

/-! Instantiate the shared transaction dispatcher on decoded Oracle payloads. -/
namespace XRPL.OracleDispatch
open OracleCheck GateDispatch
open Activation (Rules enabled)
open CommonFlight (Validity preflight1 preflightUniversal preflight2)
open AmendmentTable (featurePriceOracle)

inductive Op where
  | set (x : Packet)
  | delete (account doc : Nat)
  deriving DecidableEq, Repr

def kind : Op → Nat
  | .set _ => 51
  | .delete .. => 52

def source : Op → Nat
  | .set x => x.account
  | .delete a _ => a

def step : Op → Int
  | .set x => flight x
  | .delete .. => deleteFlight

def request (q : Request) (op : Op) : Request :=
  {q with tx := {q.tx with kind := kind op, src := source op}}

def calls (v : Validity) (op : Op) : Calls :=
  {extra := true, mask := 0x3fffffff, delegable := true, granular := false,
   validity := v, specific := step op, post := 0, threw := false}

def run (r : Rules) (q : Request) (v : Validity) (op : Op) : Int :=
  check r (request q op) (calls v op)

def common (r : Rules) (q : Request) (v : Validity) (op : Op) :=
  context r (request q op) (calls v op)

def Common (r : Rules) (q : Request) (v : Validity) (op : Op) : Prop :=
  (q.proposal = true → q.dry = true) ∧
  preflight1 (common r q v op) (request q op).tx = 0 ∧
  preflightUniversal (common r q v op) (request q op).tx = 0 ∧
  preflight2 (common r q v op) (request q op).tx = 0

variable {op : Op} {r : Rules} {q : Request} {v : Validity}

theorem registered (op : Op) :
    Activation.gate (kind op) = some featurePriceOracle.id ∧
    Activation.change (kind op) = false := by
  cases op <;> simp only [kind] <;> decide

theorem typed (r : Rules) (op : Op) :
    Activation.typeGate r (kind op) = some (enabled r featurePriceOracle.id) := by
  have nz : featurePriceOracle.id ≠ 0 := by decide
  simp [Activation.typeGate,(registered op).1,nz]

theorem open_iff :
    Activation.dispatch r (kind op) true = .proceed ↔ gate (enabled r featurePriceOracle.id) = 0 := by
  simp [Activation.dispatch_proceed,(registered op).2,typed,gate_iff]

theorem run_iff : run r q v op = 0 ↔
    gate (enabled r featurePriceOracle.id) = 0 ∧ step op = 0 ∧ Common r q v op := by
  rw [run,check_iff]
  simp [request,calls,generic,CommonFlight.invoke_iff,(registered op).2,typed,gate_iff,
    Common,common,context,and_assoc,and_comm,and_left_comm]

theorem loaded {presets : List Nat} {digest : Bool} {field : Option (List Nat)} :
    gate (enabled (Activation.loadRules presets digest field) featurePriceOracle.id) = 0 ↔
      featurePriceOracle.id ∈ presets ∨
      (digest = true ∧ featurePriceOracle.id ∈ field.getD []) := by
  rw [gate_iff,Activation.loaded]
  cases field <;> simp

theorem ordered : run r q v op =
    CommonFlight.first [if q.proposal && !q.dry then -193 else 0,
      gate (enabled r featurePriceOracle.id),
      preflight1 (common r q v op) (request q op).tx,
      preflightUniversal (common r q v op) (request q op).tx,step op,
      preflight2 (common r q v op) (request q op).tx] := by
  cases permission : enabled r featurePriceOracle.id <;>
    by_cases bad : (q.proposal && !q.dry) = true <;>
      simp only [run,check,Activation.dispatch,request,calls,typed,permission,
        (registered op).2,bad,generic,CommonFlight.invoke,CommonFlight.stages,
        CommonFlight.first,gate,common,context,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true]
  all_goals simp

theorem disabled (ok : q.proposal = true → q.dry = true)
    (off : enabled r featurePriceOracle.id = false) :
    run r q v op = -273 := by
  rw [ordered]
  have prior : (q.proposal && !q.dry) = false := by simpa using ok
  simp [prior,off,CommonFlight.first,gate]

theorem set_iff {x : Packet} : run r q v (.set x) = 0 ↔
    Activation.Active r featurePriceOracle.id ∧
    (0 < x.data.length ∧ x.data.length ≤ 10 ∧ Fields x) ∧ Common r q v (.set x) := by
  rw [run_iff,gate_iff,Activation.enabled_iff,step,flight_iff]
  rfl

theorem delete_iff {a doc : Nat} : run r q v (.delete a doc) = 0 ↔
    Activation.Active r featurePriceOracle.id ∧ Common r q v (.delete a doc) := by
  simp [run_iff,gate_iff,Activation.enabled_iff,step,deleteFlight]


end XRPL.OracleDispatch
