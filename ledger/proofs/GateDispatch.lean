import Activation
import FlightKey
import CommonStages

/-! Common transaction dispatch on a saved and a current rules snapshot. -/
namespace XRPL.GateDispatch
open CommonFlight AmendmentTable
open Activation (Rules enabled typeGate)
open CommonStages (ite_eq_iff)

structure Snapshot where
  rules : Rules
  digest : Option (Fin (2^256))

def same (x y : Snapshot) := x.digest == y.digest

def agrees (x y : Rules) := ∀ i, enabled x i = enabled y i

/-- Both values with a stored digest need a consistent amendments lookup.
    With absent digests, each set is empty except for the common presets. -/
structure Consistent (x y : Snapshot) : Prop where
  presets : ∀ i, i ∈ x.rules.presets ↔ i ∈ y.rules.presets
  absentX : x.digest = none → x.rules.ledger = []
  absentY : y.digest = none → y.rules.ledger = []
  present : ∀ d, x.digest = some d → y.digest = some d →
    ∀ i, i ∈ x.rules.ledger ↔ i ∈ y.rules.ledger

theorem equality {x y : Snapshot} (ok : Consistent x y) (eq : same x y = true) :
    agrees x.rules y.rules := by
  have pair : x.digest = y.digest := beq_iff_eq.mp eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Activation.enabled_iff,Activation.enabled_iff,Activation.Active,Activation.Active,ok.presets]
  cases h : x.digest with
  | none => rw [ok.absentX h,ok.absentY (pair.symm.trans h)]
  | some d => rw [ok.present d h (pair.symm.trans h)]

inductive Scale where
  | small | largeLegacy | large320 | large330
  deriving DecidableEq, Repr

def large (r : Rules) := enabled r featureSingleAssetVault.id ||
  enabled r featureLendingProtocol.id || enabled r featureMPTokensV2.id

def guardOn (r : Rules) := enabled r featureSingleAssetVault.id ||
  enabled r featureLendingProtocol.id || enabled r fixCleanup3_2_0.id ||
  enabled r fixCleanup3_3_0.id || enabled r featureMPTokensV2.id

def scale (r : Rules) : Scale :=
  if large r then
    if enabled r fixCleanup3_3_0.id then .large330
    else if enabled r fixCleanup3_2_0.id then .large320
    else .largeLegacy
  else .small

theorem guarded (r : Rules) (wide : large r = true) : guardOn r = true := by
  simp [large] at wide
  rcases wide with (h|h)|h <;> simp [guardOn,h]

theorem small (r : Rules) : scale r = .small ↔ large r = false := by
  simp [scale,ite_eq_iff]

theorem outside (r : Rules) (off : guardOn r = false) : scale r = .small :=
  (small r).mpr (Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (off.symm.trans (guarded r h)))

structure Request where
  tx : Tx
  sequence : Nat
  previous : Bool
  network : Nat
  dry : Bool
  proposal : Bool
  parent : Bool

/-- Outputs of per-type calls and checks, conditioned on the current snapshot.
    Error values stand for returned codes. A caught exception has its own bit. -/
structure Calls where
  extra : Bool
  mask : Nat
  delegable : Bool
  granular : Bool
  validity : Validity
  specific : Int
  post : Int
  threw : Bool

def context (r : Rules) (q : Request) (c : Calls) : Context :=
  {network := q.network, mask := c.mask, extraFeatures := c.extra,
   permission := enabled r featurePermissionDelegationV1_1.id,
   delegable := c.delegable, granular := c.granular, sponsor := enabled r featureSponsor.id,
   batch := enabled r featureBatchV1_1.id, parent := q.parent,
   cleanup32 := enabled r fixCleanup3_2_0.id, cleanup35 := enabled r fixCleanup3_5_0.id,
   dry := q.dry, weak := FlightKey.weak, validity := c.validity}

def system (r : Rules) (q : Request) :=
  CommonFlight.change q.network (enabled r featureLendingProtocol.id) q.tx q.sequence q.previous

def generic (r : Rules) (q : Request) (c : Calls) :=
  invoke (context r q c) q.tx c.specific c.post

def check (r : Rules) (q : Request) (c : Calls) : Int :=
  if q.proposal && !q.dry then -193 else
  if c.threw then -193 else
  match Activation.dispatch r q.tx.kind c.extra with
  | .unknown => -264
  | .system => system r q
  | .typeDisabled | .extraDisabled => -273
  | .proceed => generic r q c

variable {x y : Snapshot} {r u : Rules} {q : Request} {c : Calls}

theorem stable (rule : agrees r u) (q : Request) (c : Calls) :
    scale r = scale u ∧ check r q c = check u q c := by
  unfold agrees at rule
  have d : typeGate r q.tx.kind = typeGate u q.tx.kind := by
    simp only [Activation.typeGate,rule]
  simp only [scale,large,check,system,generic,context,Activation.dispatch,d,rule,and_self]

theorem check_iff : check r q c = 0 ↔
    (q.proposal = true → q.dry = true) ∧ c.threw = false ∧
    ((Activation.change q.tx.kind = true ∧ system r q = 0) ∨
     (Activation.change q.tx.kind = false ∧ typeGate r q.tx.kind = some true ∧
       c.extra = true ∧ generic r q c = 0)) := by
  rw [← Activation.dispatch_system (r := r) (extra := c.extra)]
  rw [← and_assoc (a := typeGate r q.tx.kind = some true),
    ← and_assoc (a := Activation.change q.tx.kind = false),← Activation.dispatch_proceed]
  cases h : Activation.dispatch r q.tx.kind c.extra <;>
    simp [check,h,ite_eq_iff]

theorem registered (h : check r q c = 0) :
    q.tx.kind ∈ Catalog.transactions ∧ typeGate r q.tx.kind = some true := by
  have openGate : typeGate r q.tx.kind = some true := by
    rcases (check_iff.mp h).2.2 with ⟨yes,_⟩|⟨_,pass,_⟩
    · exact Activation.ungated (Activation.change_ungated yes) r
    exact pass
  obtain ⟨i,mem,_⟩ := Activation.open_iff.mp openGate
  exact ⟨Activation.registered.mp ⟨i,Activation.gate_iff.mpr mem⟩,openGate⟩

theorem no_zero (h : check r q c = 0) :
    q.tx.src = 0 ↔ q.tx.kind ∈ [100,101,102] := by
  rw [← Activation.change_iff]
  rcases (check_iff.mp h).2.2 with ⟨yes,sys⟩|⟨no,_,_,pass⟩
  · obtain ⟨_,_,_,_,src,_⟩ := (CommonFlight.change_iff _ _ _ _ _ yes).mp sys
    simp [yes,src]
  obtain ⟨_,_,firstStage,_⟩ := (invoke_iff ..).mp pass
  have nz := ((preflight1_iff ..).mp firstStage).2.2.1
  simp [nz,no]

theorem ordinary (h : check r q c = 0) (nz : q.tx.src ≠ 0) :
    c.extra = true ∧ c.specific = 0 ∧ c.post = 0 ∧ inner q.tx.flags = q.parent ∧
    (q.parent = true → enabled r featureBatchV1_1.id = true) := by
  rcases (check_iff.mp h).2.2 with ⟨yes,_⟩|⟨_,_,extra,pass⟩
  · exact (nz ((no_zero h).mpr (Activation.change_iff.mp yes))).elim
  obtain ⟨_,_,firstStage,_,specific,_,post⟩ := (invoke_iff ..).mp pass
  obtain ⟨_,_,_,_,_,_,_,sameParent,_⟩ := (preflight1_iff ..).mp firstStage
  exact ⟨extra,specific,post,sameParent,(inner_consistent pass).2⟩

def refreshed (old now : Snapshot) (q : Request) (prev fresh : Calls) : Int :=
  if same old now then check old.rules q prev else check now.rules q fresh

theorem changed {prev fresh : Calls} (neq : x.digest ≠ y.digest) :
    refreshed x y q prev fresh = check y.rules q fresh := by
  simp [refreshed,same,neq]

theorem matches_current {prev fresh : Calls} (ok : Consistent x y)
    (unchanged : same x y = true → prev = fresh) :
    refreshed x y q prev fresh = check y.rules q fresh := by
  rw [refreshed]
  split
  · rename_i h
    rw [unchanged h]
    exact (stable (equality ok h) q fresh).2
  rfl

theorem recovery {prev fresh : Calls} (neq : x.digest ≠ y.digest)
    (original : check x.rules q prev ≠ 0) (passed : check y.rules q fresh = 0) :
    refreshed x y q prev fresh = 0 ∧ refreshed x x q prev fresh ≠ 0 := by
  rw [changed neq]
  exact ⟨passed,by simpa [refreshed,same] using original⟩

end XRPL.GateDispatch
