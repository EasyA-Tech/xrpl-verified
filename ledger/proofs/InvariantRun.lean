import InvariantCommit
import ResetSafety

/-! Construct three attempts from the same base payer observation.
    Each reset uses the fee returned by the previous step. -/
namespace XRPL.InvariantRun
open InvariantView (Context Attempt Ready)
open InvariantCommit (Plan Retry config result selected Posted)
open InvariantFallback (Candidate enter firstPass applied_iff)
open ResetSafety (Input observed)

structure InputViews where
  localCode : Int
  affected : Nat
  failHard : Bool
  retry : Bool
  initial : Attempt
  soft : Attempt
  large : Attempt
  firstLarge : Bool
  secondLarge : Bool
  dry : Bool
  payer : Input

def attempt (s : Input) (f : Int) (v : Attempt) : Retry :=
  ⟨(ResetSafety.reset s f).code,(ResetSafety.reset s f).fee,v⟩

def entry (x : Context) (i : InputViews) :=
  enter i.localCode x.authorized i.affected i.failHard i.retry
    (observed i.payer x.authorized i.initial.remaining)

def build (x : Context) (i : InputViews) : Plan :=
  let e := entry x i
  let z := attempt i.payer e.fee i.soft
  let a := firstPass e (InvariantView.inspect x i.initial e.code e.fee)
    (InvariantCommit.reset x z 147)
  ⟨e,i.initial,z,attempt i.payer a.fee i.large,i.firstLarge,i.secondLarge,i.dry⟩

def execute (x : Context) (i : InputViews) := result x (build x i)

variable {x : Context} {i : InputViews} {a : Candidate}

theorem applied_route (x : Context) (i : InputViews) :
    execute x i = ResetSafety.route i.localCode x.authorized i.affected i.failHard i.retry
      i.payer i.payer i.payer (config x (build x i)) := by rfl

theorem reset_safe (x : Context) (i : InputViews) :
    InvariantFallback.ResetSafe (config x (build x i)) :=
  ResetSafety.safe (entry x i) (config x (build x i)) i.payer i.payer

theorem price (posted : execute x i = .applied a) :
    ResetSafety.Priced i.payer x.authorized a.code a.fee :=
  ResetSafety.route_price i.localCode x.authorized i.affected i.failHard i.retry
    i.payer (config x (build x i)) a posted

theorem certified (posted : execute x i = .applied a)
    (valid : Ready x (selected x (build x i)) a.code a.fee) : Posted x (build x i) a := by
  have gate := (applied_iff.mp (show InvariantFallback.run (entry x i) (config x (build x i)) =
    .applied a from posted)).1
  exact ⟨InvariantFallback.entry_legal i.localCode x.authorized i.affected i.failHard i.retry
    (observed i.payer x.authorized i.initial.remaining) gate,reset_safe x i,posted,valid⟩

def chosen (x : Context) (i : InputViews) := selected x (build x i)

structure Admissible (x : Context) (i : InputViews) : Prop where
  policy : Accounting.policyOK (ResetSafety.policy i.payer)
  available : 0 ≤ ResetSafety.balance i.payer
  budget : 0 ≤ x.authorized ∧ x.authorized < Accounting.cap
  table : StateTable.run x.base (chosen x i).ops = some (chosen x i).table
  fresh : (chosen x i).table.destroyed = 0
  count : (InvariantView.changes x (chosen x i)).length < 2^32
  fields : ∀ c ∈ InvariantView.changes x (chosen x i), Accounting.bounded c
  cleanup : InvariantCleanup.sweep x.tx 0 = true → InvariantCleanup.enforce x.rules = true

theorem bounds (ok : Admissible x i) (posted : execute x i = .applied a) :
    0 ≤ a.fee ∧ a.fee ≤ x.authorized := by
  have limit := ResetSafety.fee_bounds i.payer x.authorized ok.policy ok.available ok.budget.1
  rcases price posted with ⟨_,eq⟩|⟨_,_,eq⟩ <;> have := ok.budget <;> omega

theorem from_run (ok : Admissible x i) (posted : execute x i = .applied a) :
    Posted x (build x i) a := by
  have h := bounds ok posted
  have f := ok.budget
  unfold Accounting.cap at f
  apply certified posted
  refine ⟨ok.table,ok.fresh,ok.count,ok.fields,by unfold InvariantWords.fits; omega,
    by unfold InvariantWords.fits; omega,?_⟩
  intro guard
  apply ok.cleanup
  simp [InvariantCleanup.sweep] at guard ⊢
  exact guard.1

theorem commit (ok : Admissible x i) (posted : execute x i = .applied a)
    (extra : List SHAMap.Key) (hd : Int) :
    let p := build x i
    let ks := StateTable.order (InvariantCommit.support x p a ++ extra)
    let u := InvariantCommit.target x p a
    ResetSafety.Priced i.payer x.authorized a.code a.fee ∧
    StateTable.burns (InvariantCommit.operations x p a) = a.fee ∧
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state u ks (hd-a.fee)) a.fee x.authorized := by
  have ready := from_run ok posted
  exact ⟨price posted,(InvariantCommit.single_charge ready).2.2.1,
    InvariantCommit.committed ready (fun _ h => List.mem_append_left extra h) hd⟩

theorem inner (x : Context) (i : InputViews) (minimum : Option Int)
    (row : Option CommonStages.PayerRow)
    (pass : CommonStages.checkFee (some x.authorized) true minimum (ResetSafety.payer i.payer) row = 0)
    (pol : Accounting.policyOK (ResetSafety.policy i.payer)) (cash : 0 ≤ ResetSafety.balance i.payer) :
    (execute x i).burn false = 0 :=
  ResetSafety.route_batch i.localCode x.authorized i.affected i.failHard i.retry
    i.payer (config x (build x i)) minimum row pass pol cash

end XRPL.InvariantRun
