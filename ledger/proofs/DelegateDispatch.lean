import DelegateSet
import GateDispatch

/-! DelegateSet as an ordinary type-64 request in the common dispatcher. -/
namespace XRPL.DelegateDispatch
open DelegateSet GateDispatch
open Activation (Rules enabled)
open AmendmentTable (featurePermissionDelegationV1_1)
open CommonFlight (Validity preflight1 preflightUniversal preflight2)

def request (q : Request) (x : Packet) : Request :=
  {q with tx := {q.tx with kind := 64, src := x.account}}

def calls (r : Rules) (v : Validity) (x : Packet) : Calls :=
  {extra := true, mask := 0x3fffffff, delegable := false,
   granular := false, validity := v, specific := flight r x, post := 0, threw := false}

def run (r : Rules) (q : Request) (v : Validity) (x : Packet) : Int :=
  check r (request q x) (calls r v x)

def common (r : Rules) (q : Request) (v : Validity) (x : Packet) :=
  context r (request q x) (calls r v x)

def Common (r : Rules) (q : Request) (v : Validity) (x : Packet) : Prop :=
  (q.proposal = true → q.dry = true) ∧
  preflight1 (common r q v x) (request q x).tx = 0 ∧
  preflightUniversal (common r q v x) (request q x).tx = 0 ∧
  preflight2 (common r q v x) (request q x).tx = 0

def evaluate (r : Rules) (q : Request) (v : Validity) (x : Packet)
    (old : Option Row) (f : Facts) : Result :=
  if run r q v x ≠ 0 then fail old (run r q v x) else execute r x old f

variable {x : Packet} {r : Rules} {q : Request} {v : Validity}
  {old : Option Row} {f : Facts}

theorem registered :
    Activation.gate 64 = some featurePermissionDelegationV1_1.id ∧
    Activation.change 64 = false := by decide

theorem restricted (r : Rules) : DelegateRegistry.delegable r 65 = false ∧
    DelegateRegistry.hasGranular 64 = false := by
  have h : DelegateRegistry.target 65 = none ∧ DelegateRegistry.decode 65 = some 64 ∧
      64 ∉ DelegateRegistry.full := by decide
  exact ⟨by simp [DelegateRegistry.delegable,h.1,h.2.1,h.2.2], by decide⟩

theorem typed (r : Rules) :
    Activation.typeGate r 64 = some (enabled r featurePermissionDelegationV1_1.id) := by
  have nz : featurePermissionDelegationV1_1.id ≠ 0 := by decide
  simp [Activation.typeGate,registered.1,nz]

theorem run_iff : run r q v x = 0 ↔
    Activation.Active r featurePermissionDelegationV1_1.id ∧ flight r x = 0 ∧ Common r q v x := by
  rw [run,check_iff]
  simp [request,calls,generic,CommonFlight.invoke_iff,registered.2,typed,
    Activation.enabled_iff,Common,common,context,and_assoc,and_comm,and_left_comm]

theorem ordered : run r q v x =
    CommonFlight.first [if q.proposal && !q.dry then -193 else 0,
      if enabled r featurePermissionDelegationV1_1.id then 0 else -273,
      preflight1 (common r q v x) (request q x).tx,
      preflightUniversal (common r q v x) (request q x).tx,flight r x,
      preflight2 (common r q v x) (request q x).tx] := by
  cases permission : enabled r featurePermissionDelegationV1_1.id <;>
    by_cases bad : (q.proposal && !q.dry) = true <;>
      simp only [run,check,Activation.dispatch,request,calls,typed,permission,
        registered.2,bad,generic,CommonFlight.invoke,CommonFlight.stages,
        CommonFlight.first,common,context,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true]
  all_goals simp

theorem evaluate_iff : (evaluate r q v x old f).code = 0 ↔
    Activation.Active r featurePermissionDelegationV1_1.id ∧ Common r q v x ∧
      (execute r x old f).code = 0 := by
  have stages : (evaluate r q v x old f).code = 0 ↔
      run r q v x = 0 ∧ (execute r x old f).code = 0 := by
    by_cases pass : run r q v x = 0 <;> simp [evaluate,pass,fail]
  rw [stages,run_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.2,h.2⟩
  · exact fun h => ⟨⟨h.1,(execute_iff.mp h.2.2).1,h.2.1⟩,h.2.2⟩

theorem dispatch_effect : Effect x f old (evaluate r q v x old f) := by
  unfold evaluate
  split
  · exact .failed _ _ (by assumption)
  · exact effect

theorem dispatch_preserves (ok : AtKey (key x) old) (well : Well old) :
    AtKey (key x) (evaluate r q v x old f).row ∧ Well (evaluate r q v x old f).row := by
  unfold evaluate
  split
  · exact ⟨ok,well⟩
  · exact ⟨preserves_key ok,preserves ok well⟩

theorem flags_and_origin (h : run r q v x = 0) :
    q.tx.delegate = none ∧ q.tx.flags &&& 0x3fffffff = 0 ∧
    CommonFlight.inner q.tx.flags = q.parent := by
  have facts := (CommonFlight.preflight1_iff _ _).mp (run_iff.mp h).2.2.2.1
  have sent := (CommonFlight.delegation_iff _ _ _ _ _).mp facts.1
  have mask := (CommonFlight.zero_iff _ _ _ _ _ _).mp facts.2.1
  refine ⟨?_, mask.2.2.2, facts.2.2.2.2.2.2.2.1⟩
  cases e : q.tx.delegate with
  | none => rfl
  | some a =>
    have impossible := (sent a e).2.2
    simp [common,context,calls] at impossible

theorem stable_flight {s : Rules} (same : GateDispatch.agrees r s) :
    flight r x = flight s x := by
  have each : DelegateRegistry.delegable r = DelegateRegistry.delegable s := by
    funext p
    unfold GateDispatch.agrees at same
    simp only [DelegateRegistry.delegable,DelegateRegistry.active,Activation.typeGate,same]
  simp only [flight,each]

theorem refresh {before now : GateDispatch.Snapshot} (same : GateDispatch.Consistent before now) :
    GateDispatch.refreshed before now (request q x) (calls before.rules v x) (calls now.rules v x) =
    run now.rules q v x := by
  apply GateDispatch.matches_current same
  intro eq
  simp only [calls,stable_flight (GateDispatch.equality same eq)]


end XRPL.DelegateDispatch
