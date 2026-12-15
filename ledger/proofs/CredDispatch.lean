import CredCases
import GateDispatch

/-! Rule-dependent flags, declared feature and ordinary dispatcher for
    CredentialCreate, CredentialAccept and CredentialDelete. -/
namespace XRPL.CredDispatch
open CredActions GateDispatch
open Activation (Rules enabled)
open CommonFlight (Validity preflight1 preflightUniversal preflight2)
open AmendmentTable (featureCredentials fixInvalidTxFlags fixCleanup3_3_0)

def kind : Op → Nat
  | .create .. => 58
  | .accept .. => 59
  | .delete .. => 60

def request (q : Request) (x : Packet) : Request :=
  {q with tx := {q.tx with kind := kind x.action, src := x.account}}

def calls (r : Rules) (v : Validity) (x : Packet) : Calls :=
  {extra := true, mask := mask (enabled r fixInvalidTxFlags.id), delegable := true,
   granular := false, validity := v, specific := flight x, post := 0, threw := false}

def run (r : Rules) (q : Request) (v : Validity) (x : Packet) : Int :=
  check r (request q x) (calls r v x)

def common (r : Rules) (q : Request) (v : Validity) (x : Packet) :=
  context r (request q x) (calls r v x)

def Common (r : Rules) (q : Request) (v : Validity) (x : Packet) : Prop :=
  (q.proposal = true → q.dry = true) ∧
  preflight1 (common r q v x) (request q x).tx = 0 ∧
  preflightUniversal (common r q v x) (request q x).tx = 0 ∧
  preflight2 (common r q v x) (request q x).tx = 0

def facts (r : Rules) (f : Facts) : Facts := {f with fix33 := enabled r fixCleanup3_3_0.id}

def evaluate (r : Rules) (q : Request) (v : Validity) (x : Packet)
    (old : Option Row) (f : Facts) : Result :=
  if run r q v x ≠ 0 then stop (run r q v x) old else execute x old (facts r f)

variable {x : Packet} {r : Rules} {q : Request} {v : Validity}
  {old : Option Row} {f : Facts}

theorem registered (op : Op) :
    Activation.gate (kind op) = some featureCredentials.id ∧
    Activation.change (kind op) = false := by
  cases op <;> simp only [kind] <;> decide

theorem typed (r : Rules) (op : Op) :
    Activation.typeGate r (kind op) = some (enabled r featureCredentials.id) := by
  have nz : featureCredentials.id ≠ 0 := by decide
  simp [Activation.typeGate,(registered op).1,nz]

theorem open_iff (op : Op) :
    Activation.dispatch r (kind op) true = .proceed ↔ gate (enabled r featureCredentials.id) = 0 := by
  simp [Activation.dispatch_proceed,(registered op).2,typed,gate_iff]

theorem run_iff : run r q v x = 0 ↔
    gate (enabled r featureCredentials.id) = 0 ∧ flight x = 0 ∧ Common r q v x := by
  rw [run,check_iff]
  simp [request,calls,generic,CommonFlight.invoke_iff,(registered x.action).2,typed,gate_iff,
    Common,common,context,and_assoc,and_comm,and_left_comm]

theorem ordered : run r q v x =
    CommonFlight.first [if q.proposal && !q.dry then -193 else 0,
      gate (enabled r featureCredentials.id),
      preflight1 (common r q v x) (request q x).tx,
      preflightUniversal (common r q v x) (request q x).tx,flight x,
      preflight2 (common r q v x) (request q x).tx] := by
  cases permission : enabled r featureCredentials.id <;>
    by_cases bad : (q.proposal && !q.dry) = true <;>
      simp only [run,check,Activation.dispatch,request,calls,typed,permission,
        (registered x.action).2,bad,generic,CommonFlight.invoke,CommonFlight.stages,
        CommonFlight.first,gate,common,context,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true]
  all_goals simp

theorem disabled (ok : q.proposal = true → q.dry = true)
    (off : enabled r featureCredentials.id = false) : run r q v x = -273 := by
  rw [ordered]
  have prior : (q.proposal && !q.dry) = false := by simpa using ok
  simp [prior,off,CommonFlight.first,gate]

theorem flags (n : Nat) :
    n &&& mask (enabled r fixInvalidTxFlags.id) = 0 ↔
      (Activation.Active r fixInvalidTxFlags.id → n &&& 0x3fffffff = 0) := by
  cases e : enabled r fixInvalidTxFlags.id <;>
    simp [mask,← Activation.enabled_iff,e]

theorem reject_pseudo {s : Nat} {uri : Option (List Nat)} {t : Option Nat}
    (op : x.action = .create s uri t) :
    claim x old (facts r f) = 196 ↔
      f.subjectExists = true ∧ old = none ∧
        Activation.Active r fixCleanup3_3_0.id ∧ f.pseudo = true := by
  cases old <;> simp [CredCases.claim_result,op,facts,Activation.enabled_iff]

theorem evaluate_iff : (evaluate r q v x old f).code = 0 ↔
    Activation.Active r featureCredentials.id ∧ Common r q v x ∧
      (execute x old (facts r f)).code = 0 := by
  have stages : (evaluate r q v x old f).code = 0 ↔
      run r q v x = 0 ∧ (execute x old (facts r f)).code = 0 := by
    by_cases pass : run r q v x = 0 <;> simp [evaluate,pass,stop]
  rw [stages,run_iff,gate_iff,Activation.enabled_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.2,h.2⟩
  · exact fun h => ⟨⟨h.1,(execute_iff.mp h.2.2).1,h.2.1⟩,h.2.2⟩

theorem dispatch_effect (ok : AtKey (key x) old) :
    Effect (key x) old (evaluate r q v x old f) := by
  unfold evaluate
  split
  · exact .failed _ _ (by assumption)
  · exact effect ok

theorem dispatch_preserves (ok : AtKey (key x) old) :
    AtKey (key x) (evaluate r q v x old f).row := by
  unfold evaluate
  split
  · exact ok
  · exact preserves ok


end XRPL.CredDispatch
