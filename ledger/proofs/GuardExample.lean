import GuardMachine
import InvariantExample

/-! Two synthetic views differing only at the account sequence observation. -/
namespace XRPL.GuardExample
open InvariantExample (sender receiver payer edit)
open InvariantView (Context Attempt)
open InvariantRun (InputViews)
open GuardView (Data model)
open InvariantFallback (Outcome)

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

def start : StateTable.Base := fun k =>
  if TreeUpdate.sameKey k sender then some (.account 100) else none

def rules : Activation.Rules := ⟨[],[AmendmentTable.fixCleanup3_1_3.id]⟩
def x : Context := ⟨start,0,rules,2⟩
def original := InvariantExample.view start
  [.atKey receiver (.insert ⟨2,.account 20⟩),edit sender 78]
def reset := InvariantExample.view start [edit sender 98]
def input : InputViews := ⟨0,2,false,false,original,reset,reset,false,false,false,payer 100⟩

def data (n : Nat) : Data :=
  ⟨1000,fun _ => {accounts := fun k =>
    {sequence := if TreeUpdate.sameKey k receiver then n else 2}}⟩

def load (n : Nat) := GuardView.run x (data n) input
def call (n : Nat) := InvariantRun.execute x (load n)
def output (n : Nat) : Option (Int × Int × Option Accounting.Entry × Option Accounting.Entry) :=
  match call n with
  | .applied a =>
    let final := InvariantCommit.target x (model x (data n) input) a
    some (a.code,a.fee,final sender,final receiver)
  | _ => none

theorem initial : start sender = some (.account 100) ∧ start receiver = none := by decide

theorem journals :
    (StateTable.run start original.ops).isSome = true ∧
    (StateTable.run start reset.ops).isSome = true := by decide

theorem first_keys : StateTable.domain original.ops [] = [sender,receiver] :=
  InvariantExample.first_keys

theorem second_keys : StateTable.domain reset.ops [] = [sender] :=
  InvariantExample.single_key 98

theorem equal_xrp :
    Accounting.accepts (InvariantView.changes x original) 2 2 = true ∧
    Accounting.accepts (InvariantView.changes x reset) 2 2 = true := by
  unfold InvariantView.changes
  rw [first_keys,second_keys]
  decide

def tests (n : Nat) := InvariantView.inspect x (load n).initial 0 2
def testsReset (n : Nat) := InvariantView.inspect x (load n).soft 147 2

theorem first :
    InvariantDispatch.check .full 0 (tests 1000) = 0 ∧
    InvariantDispatch.check .full 0 (tests 1001) = 147 := by
  simp only [tests,load,GuardView.run,GuardRoute.install,GuardRoute.applyAt,input,
    InvariantView.inspect,GuardView.update]
  delta InvariantView.finalize GuardView.final
  simp only [InvariantView.changes,InvariantView.records,GuardView.accounts,GuardView.amounts,GuardView.lines,
    InvariantAmounts.rows,FreezeLines.attach,first_keys]
  decide

theorem second :
    InvariantDispatch.check .protocolOnly 147 (testsReset 1001) = 147 := by
  simp only [testsReset,load,GuardView.run,GuardRoute.install,GuardRoute.applyAt,input,
    InvariantView.inspect,GuardView.update]
  delta InvariantView.finalize GuardView.final
  simp only [InvariantView.changes,InvariantView.records,GuardView.accounts,GuardView.amounts,GuardView.lines,
    InvariantAmounts.rows,FreezeLines.attach,second_keys]
  decide

def plan (n : Nat) := model x (data n) input
def cfg (n : Nat) := InvariantCommit.config x (plan n)
def paid : InvariantFallback.Candidate := ⟨0,2,some .full,tests 1000⟩
def claim : InvariantFallback.Candidate := ⟨147,2,some .protocolOnly,testsReset 1001⟩

theorem applied : call 1000 = .applied paid ∧ call 1001 = .applied claim := by
  constructor
  · exact InvariantFallback.keep_original (e := (plan 1000).entry) (f := cfg 1000)
      rfl (.inl rfl) (by decide) (by decide) rfl rfl
      ((InvariantDispatch.legal_iff (result := 0) (.inl rfl)).mp first.1)
  · have good : InvariantFallback.checked (plan 1001).entry (cfg 1001) = claim := by
      change (if InvariantDispatch.check .full 0 (tests 1001) = 147 then
        InvariantFallback.resetToFeeClaim 147 (cfg 1001).invariantReset
        else InvariantFallback.Candidate.mk (InvariantDispatch.check .full 0 (tests 1001))
          2 (some .full) (tests 1001)) = _
      rw [first.2,if_pos rfl]
      change InvariantFallback.Candidate.mk
        (if InvariantDispatch.check .protocolOnly 147 (testsReset 1001) ≠ 147
          then -182 else 147) 2 (some .protocolOnly) (testsReset 1001) = _
      rw [second]; rfl
    apply InvariantFallback.applied_iff (e := (plan 1001).entry) (f := cfg 1001) |>.mpr
    rw [good]
    exact ⟨rfl,.inr (by decide),by decide,rfl, .inl ⟨rfl,rfl⟩⟩

theorem choice : InvariantCommit.selected x (plan 1000) = (load 1000).initial ∧
    InvariantCommit.selected x (plan 1001) = (load 1001).soft := by
  constructor
  · change (if InvariantDispatch.check .full 0 (tests 1000) = 147 then (load 1000).soft
            else (load 1000).initial) = _
    rw [first.1]; rfl
  · change (if InvariantDispatch.check .full 0 (tests 1001) = 147 then (load 1001).soft
            else (load 1001).initial) = _
    rw [first.2]; rfl

theorem outcomes :
    output 1000 = some (0,2,some (.account 78),some (.account 20)) ∧
    output 1001 = some (147,2,some (.account 98),none) := by
  have sel := choice
  unfold plan at sel
  simp only [output,applied,InvariantCommit.target,InvariantCommit.outgoing,sel]
  decide

theorem admissible :
    InvariantRun.Admissible x (load 1000) ∧ InvariantRun.Admissible x (load 1001) := by
  have p : InvariantRun.chosen x (load 1000) = (load 1000).initial := choice.1
  have c : InvariantRun.chosen x (load 1001) = (load 1001).soft := choice.2
  constructor
  · refine ⟨?_,by decide,by decide,?_,?_,?_,?_,?_⟩
    · trivial
    · rw [p]; exact InvariantExample.hit start _ journals.1
    · rw [p]; decide
    · rw [p]; change (InvariantView.changes x original).length < 2^32
      rw [InvariantView.changes,first_keys]; decide
    · rw [p]; change ∀ c ∈ InvariantView.changes x original, Accounting.bounded c
      rw [InvariantView.changes,first_keys]
      change ∀ c ∈ ([⟨some (.account 100),.account 78,false⟩,⟨none,.account 20,false⟩] : List Accounting.Change), Accounting.bounded c
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      unfold Accounting.bounded
      decide
    · intro bad; contradiction
  · refine ⟨?_,by decide,by decide,?_,?_,?_,?_,?_⟩
    · trivial
    · rw [c]; exact InvariantExample.hit start _ journals.2
    · rw [c]; decide
    · rw [c]; change (InvariantView.changes x reset).length < 2^32
      rw [InvariantView.changes,second_keys]; decide
    · rw [c]; change ∀ c ∈ InvariantView.changes x reset, Accounting.bounded c
      rw [InvariantView.changes,second_keys]
      change ∀ c ∈ ([⟨some (.account 100),.account 98,false⟩] : List Accounting.Change), Accounting.bounded c
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      unfold Accounting.bounded
      decide
    · intro bad; contradiction

theorem actual :
    InvariantCommit.Posted x (plan 1000) paid ∧ InvariantCommit.Posted x (plan 1001) claim :=
  ⟨InvariantRun.from_run admissible.1 applied.1,InvariantRun.from_run admissible.2 applied.2⟩

theorem sound : GuardState.Sound start := by
  intro k
  unfold start
  split
  · unfold GuardState.Valid; decide
  trivial

theorem both :
    GuardState.Sound (InvariantCommit.target x (plan 1000) paid) ∧
    GuardState.Sound (InvariantCommit.target x (plan 1001) claim) :=
  ⟨GuardState.preserve (d := data 1000) (i := input) actual.1 (by decide) sound,
    GuardState.preserve (d := data 1001) (i := input) actual.2 (by decide) sound⟩

def narrow (r : InvariantCreation.Row) :=
  decide (InvariantCleanup.target r.1 < 2^16 ∧ r.2.sequence < 2^32 ∧ r.2.flags < 2^32)
def notEscrow (r : InvariantAmounts.Row) :=
  InvariantCleanup.source r.1 != some 117 && InvariantCleanup.target r.1 != 117

theorem fields {d : Data} {s : GuardRoute.Stage}
    (height : d.height < 2^32)
    (acc : (GuardView.accounts x (GuardRoute.atStage input s) (d.extra s)).all narrow = true)
    (esc : (GuardView.amounts x (GuardRoute.atStage input s) (d.extra s)).all notEscrow = true) :
    GuardMachine.Width x d.height (d.extra s) (GuardRoute.atStage input s) := by
  refine ⟨height,?_,?_⟩
  · intro e mem
    have p := of_decide_eq_true (List.all_eq_true.mp acc e mem)
    exact ⟨p.1,fun _ => p.2⟩
  · intro e mem
    have p := List.all_eq_true.mp esc e mem
    simp [notEscrow] at p
    exact ⟨fun h => (p.1 h).elim,fun h => (p.2 h).elim⟩

theorem widths :
    GuardMachine.AllWidths x (data 1000) input ∧ GuardMachine.AllWidths x (data 1001) input := by
  constructor <;> intro s <;> apply fields <;> cases s <;>
    simp only [GuardView.accounts,GuardView.amounts,InvariantAmounts.rows,
      GuardRoute.atStage,input,first_keys,second_keys,data] <;> decide

theorem words :
    InvariantRun.execute x (GuardRoute.install x input (GuardMachine.machine x (data 1000))) =
      .applied paid ∧
    InvariantRun.execute x (GuardRoute.install x input (GuardMachine.machine x (data 1001))) =
      .applied claim := by
  rw [GuardMachine.same_outcome widths.1,GuardMachine.same_outcome widths.2]
  exact applied

end XRPL.GuardExample
