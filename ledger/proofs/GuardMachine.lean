import GuardState
import GuardCreation
import GuardEscrow

/-! Full substitution of the generated terms for five invariant results.
    This includes candidates that will be rejected or discarded. -/
namespace XRPL.GuardMachine
open GuardView (Data Observations model view obs update fixed accounts amounts lines)
open GuardRoute (Stage Update install atStage)
open InvariantView (Context Attempt)
open InvariantRun (InputViews)
open InvariantCommit (Posted)
open InvariantFallback (Candidate)

structure Width (x : Context) (height : Nat) (o : Observations) (t : Attempt) : Prop where
  sequence : height < 2^32
  account : ∀ e ∈ accounts x t o, GuardCreation.Width e
  escrow : ∀ e ∈ amounts x t o, GuardEscrow.Width e

def machine (x : Context) (d : Data) : Update := fun s t rc k =>
  let o := d.extra s
  let rs := lines x t o
  let vs := amounts x t o
  match k with
  | .NoXRPTrustLines => some (!(rs.foldl (GuardLines.issue (fixed x)) false))
  | .NoDeepFreezeTrustLinesWithoutFreeze =>
    some (!(rs.foldl (GuardLines.freeze (fixed x)) false))
  | .NoBadOffers => some (!(vs.foldl GuardOffers.step false))
  | .NoZeroEscrow => some (GuardEscrow.finalizer (fixed x) vs)
  | .ValidNewAccountRoot =>
    some (GuardCreation.check x.rules x.tx d.height rc (accounts x t o))
  | other => update x d s t rc other

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate}
  {s : Stage} {t : Attempt}

theorem final (ok : Width x d.height (d.extra s) t) (rc : Int) :
    machine x d s t rc = update x d s t rc := by
  have line := GuardLines.finalizers (fixed x) (lines x t (d.extra s))
  have escrow := GuardEscrow.finalizers (fixed x) (amounts x t (d.extra s)) ok.escrow
  have account := GuardCreation.check_eq (r := x.rules) (tx := x.tx) (rc := rc)
    ok.account ok.sequence
  funext k
  cases k <;> first | rfl | exact congrArg some line.1 | exact congrArg some line.2 |
    exact congrArg some escrow | exact congrArg some account |
    exact congrArg some (GuardOffers.finalizer _)

def AllWidths (x : Context) (d : Data) (i : InputViews) :=
  ∀ s, Width x d.height (d.extra s) (atStage i s)

theorem substitute (ok : AllWidths x d i) :
    install x i (machine x d) = GuardView.run x d i := by
  unfold GuardView.run install GuardRoute.applyAt
  have orig := final (d := d) (ok .original)
  have soft := final (d := d) (ok .soft)
  have large := final (d := d) (ok .large)
  simp only [atStage] at orig soft large
  rw [orig,soft,large]

theorem same_outcome (ok : AllWidths x d i) :
    InvariantRun.execute x (install x i (machine x d)) =
      InvariantRun.execute x (GuardView.run x d i) := by
  rw [substitute ok]

theorem same_view (ok : AllWidths x d i) :
    InvariantRun.chosen x (install x i (machine x d)) =
      InvariantRun.chosen x (GuardView.run x d i) := by
  rw [substitute ok]

theorem chosen_width (ok : Posted x (model x d i) a) (height : d.height < 2^32)
    (fields : ∀ e ∈ accounts x (view x d i) (obs x d i),
      InvariantCreation.created e = true → e.2.sequence < 2^32 ∧ e.2.flags < 2^32)
    (legacy : fixed x = false → ∀ c ∈ InvariantView.changes x (view x d i),
      GuardEscrow.Retained c) :
    Width x d.height (obs x d i) (view x d i) := by
  obtain ⟨_,_,pass⟩ := GuardRoute.selected_pass (u := update x d) (i := i) ok
  have all := (InvariantView.checks pass).2.2.2
  have good : (InvariantView.records x (view x d i)).all InvariantCleanup.typeOK = true := all
  rw [← (GuardView.aligned x (view x d i) (obs x d i)).1] at good
  refine ⟨height,?_,?_⟩
  · intro e member
    have legal := List.all_eq_true.mp good _ (List.mem_map_of_mem member)
    exact ⟨GuardCreation.catalog_width legal,fields e member⟩
  · cases flag : fixed x with
    | false => exact (GuardEscrow.rows_width (GuardState.base ok) _).mpr (legacy flag)
    | true =>
      have es := (GuardView.meaning ok).escrows
      rw [if_pos flag] at es
      exact fun e m => GuardEscrow.qualified (es e m)

theorem commit (w : AllWidths x d i)
    (h : InvariantRun.Admissible x (install x i (machine x d)))
    (inc : InvariantRun.execute x (install x i (machine x d)) = .applied a)
    (keys : List SHAMap.Key) (hd : Int) :
    let p := InvariantRun.build x (install x i (machine x d))
    let ks := StateTable.order (InvariantCommit.support x p a ++ keys)
    let u := InvariantCommit.target x p a
    GuardView.Meaning x d.height (obs x d i) (view x d i) a.code ∧
    ResetSafety.Priced i.payer x.authorized a.code a.fee ∧
    StateTable.burns (InvariantCommit.operations x p a) = a.fee ∧
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state u ks (hd-a.fee)) a.fee x.authorized := by
  rw [substitute w] at h inc ⊢
  have posted : Posted x (model x d i) a := InvariantRun.from_run h inc
  exact ⟨GuardView.meaning posted, InvariantRun.commit h inc keys hd⟩

end XRPL.GuardMachine
