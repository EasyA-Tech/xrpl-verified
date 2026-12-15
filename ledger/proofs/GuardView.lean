import GuardRoute
import GuardOffers
import InvariantEscrow
import InvariantPseudo
import FreezeTransfers

/-! Eight additional finalizers on the selected state-table journal. -/
namespace XRPL.GuardView
open GuardRoute (Stage applyAt install plan kept)
open InvariantView (Context Attempt inspect records changes)
open InvariantRun (InputViews)
open InvariantDispatch (Check Correct Scope)
open InvariantCommit (Posted)
open InvariantFallback (Candidate)
open SHAMap (Key)

structure Observations where
  amounts : Key → InvariantAmounts.Fields := fun _ => {}
  accounts : Key → InvariantCreation.Fields := fun _ => {}
  lines : Key → FreezeLines.Extra := fun _ => {}
  pseudo : InvariantPseudo.View := {}
  transfers : FreezeTransfers.Env := {}

structure Data where
  height : Nat
  extra : Stage → Observations := fun _ => {}

/-- The Transactor rules guard installs the view snapshot during checking. -/
def current (r : Option Activation.Rules) :=
  r.elim true fun rules => Activation.enabled rules AmendmentTable.fixCleanup3_1_3.id

def fixed (x : Context) := current (some x.rules)

theorem lookup (x : Context) :
    current none = true ∧ (fixed x = true ↔
      Activation.Active x.rules AmendmentTable.fixCleanup3_1_3.id) :=
  ⟨rfl,Activation.enabled_iff⟩

def accounts (x : Context) (t : Attempt) (o : Observations) : List InvariantCreation.Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (⟨kc.2,t.lookups kc.1⟩,o.accounts kc.1)

def amounts (x : Context) (t : Attempt) (o : Observations) := InvariantAmounts.rows x t o.amounts
def lines (x : Context) (t : Attempt) (o : Observations) := FreezeLines.attach x t o.lines

theorem aligned (x : Context) (t : Attempt) (o : Observations) :
    (accounts x t o).map Prod.fst = records x t ∧
    (amounts x t o).map Prod.fst = records x t ∧
    (lines x t o).map Prod.fst = records x t := by
  refine ⟨?_, InvariantAmounts.rows_eq .., FreezeLines.attach_eq ..⟩
  rw [accounts,List.map_map]
  rfl

theorem size (x : Context) (t : Attempt) (o : Observations) :
    (accounts x t o).length = (changes x t).length := by
  rw [← InvariantView.records_count, ← (aligned x t o).1,List.length_map]

def final (x : Context) (height : Nat) (o : Observations) (t : Attempt) (rc : Int) :
    Check → Option Bool
  | .NoBadOffers => some (InvariantAmounts.offers (amounts x t o))
  | .NoZeroEscrow => some (InvariantEscrow.check x.rules (amounts x t o))
  | .NoXRPTrustLines => some (FreezeLines.noXRP (fixed x) (lines x t o))
  | .NoDeepFreezeTrustLinesWithoutFreeze => some (FreezeLines.noDeep (fixed x) (lines x t o))
  | .TransfersNotFrozen => some (FreezeTransfers.check x.rules x.tx o.transfers (lines x t o))
  | .ValidNewAccountRoot =>
    some (InvariantCreation.check x.rules x.tx height rc (accounts x t o))
  | .ValidPseudoAccounts => some (InvariantPseudo.check x.rules o.pseudo (accounts x t o))
  | .ObjectHasPseudoAccount => some (InvariantPseudo.deleted x.rules o.pseudo (accounts x t o))
  | k => t.remaining.finalize k

def update (x : Context) (d : Data) : GuardRoute.Update := fun s => final x d.height (d.extra s)

def run (x : Context) (d : Data) (i : InputViews) := install x i (update x d)
def model (x : Context) (d : Data) (i : InputViews) := plan x i (update x d)
def view (x : Context) (d : Data) (i : InputViews) := kept x i (update x d)
def obs (x : Context) (d : Data) (i : InputViews) := d.extra (GuardRoute.round x (model x d i))

structure Checks (x : Context) (height : Nat) (o : Observations) (t : Attempt) (rc : Int) : Prop where
  offers : InvariantAmounts.offers (amounts x t o) = true
  escrow : InvariantEscrow.check x.rules (amounts x t o) = true
  issue : FreezeLines.noXRP (fixed x) (lines x t o) = true
  freeze : FreezeLines.noDeep (fixed x) (lines x t o) = true
  transfers : FreezeTransfers.check x.rules x.tx o.transfers (lines x t o) = true
  creation : InvariantCreation.check x.rules x.tx height rc (accounts x t o) = true
  pseudo : InvariantPseudo.check x.rules o.pseudo (accounts x t o) = true
  deleted : InvariantPseudo.deleted x.rules o.pseudo (accounts x t o) = true

variable {x : Context} {d : Data} {i : InputViews} {s : Stage} {t : Attempt}
  {scope : Scope} {rc fee : Int} {a : Candidate}

theorem extract (ok : Correct scope
    (inspect x (applyAt (update x d) s t rc) rc fee)) :
    Checks x d.height (d.extra s) t rc := by
  have yes : ∀ k : Check, k ≠ .transaction →
      InvariantView.finalize x (applyAt (update x d) s t rc) rc fee k = some true :=
    fun k hk => ok.2.2.2 k ((InvariantDispatch.selected scope k).mpr (.inl hk))
  exact ⟨Option.some.inj (yes .NoBadOffers (by decide)),
    Option.some.inj (yes .NoZeroEscrow (by decide)),
    Option.some.inj (yes .NoXRPTrustLines (by decide)),
    Option.some.inj (yes .NoDeepFreezeTrustLinesWithoutFreeze (by decide)),
    Option.some.inj (yes .TransfersNotFrozen (by decide)),
    Option.some.inj (yes .ValidNewAccountRoot (by decide)),
    Option.some.inj (yes .ValidPseudoAccounts (by decide)),
    Option.some.inj (yes .ObjectHasPseudoAccount (by decide))⟩

theorem accepted (h : Posted x (model x d i) a) :
    Checks x d.height (obs x d i) (view x d i) a.code := by
  obtain ⟨_,_,good⟩ := GuardRoute.selected_pass (u := update x d) (i := i) h
  exact extract good

theorem committed (h : InvariantRun.Admissible x (run x d i))
    (inc : InvariantRun.execute x (run x d i) = .applied a) (keys : List Key) (hd : Int) :
    let p := model x d i
    let ks := StateTable.order (InvariantCommit.support x p a ++ keys)
    let u := InvariantCommit.target x p a
    Checks x d.height (obs x d i) (view x d i) a.code ∧
    ResetSafety.Priced i.payer x.authorized a.code a.fee ∧
    StateTable.burns (InvariantCommit.operations x p a) = a.fee ∧
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state u ks (hd-a.fee)) a.fee x.authorized := by
  exact ⟨accepted (x := x) (i := i) (d := d) (InvariantRun.from_run h inc),
    InvariantRun.commit h inc keys hd⟩

/-- A statement over entries and transfer legs, independent of the pass outcomes. -/
structure Meaning (x : Context) (height : Nat) (o : Observations) (t : Attempt) (rc : Int) : Prop where
  fair : ∀ e ∈ amounts x t o, InvariantAmounts.OfferOK e
  escrows : if fixed x then ∀ e ∈ amounts x t o, InvariantEscrow.Good e
            else InvariantEscrow.Legacy (amounts x t o)
  issued : ∀ l, FreezeLines.Selected (fixed x) (lines x t o) l →
    l.lowAsset ≠ some 0 ∧ l.highAsset ≠ some 0
  paired : ∀ l, FreezeLines.Selected (fixed x) (lines x t o) l →
    (FreezeLines.lowDeep l = true → FreezeLines.lowFreeze l = true) ∧
    (FreezeLines.highDeep l = true → FreezeLines.highFreeze l = true)
  safe : FreezePolicy.enforce x.rules = true →
    ∀ h, FreezeGroups.First (FreezeGroups.legs (lines x t o)) h →
      ∃ acct, FreezeTransfers.issuer o.transfers (lines x t o) h.endpoint = some acct ∧
      FreezeTransfers.Safe x.rules x.tx o.transfers acct
        (FreezeGroups.legs (lines x t o)) (FreezeGroups.key h)
  creation : InvariantCreation.creations (accounts x t o) = [] ∨
    ∃ e, InvariantCreation.creations (accounts x t o) = [e] ∧
      InvariantCreation.Allowed x.rules x.tx height rc e
  roots : InvariantPseudo.enforce x.rules = true →
    ∀ e ∈ accounts x t o, InvariantPseudo.candidate e = true → InvariantPseudo.valid e = true
  links : InvariantPseudo.ownership x.rules = true →
    ∀ p ∈ InvariantPseudo.links (accounts x t o), InvariantPseudo.linked o.pseudo p = true
  gone : InvariantPseudo.removal x.rules = true →
    ∀ e ∈ accounts x t o, InvariantPseudo.killed e = true →
      ∃ id, e.2.formerAccount = some id ∧ o.pseudo.existsAccount id = false

theorem equivalent {height : Nat} {o : Observations}
    (small : (changes x t).length < 2^32) :
    Checks x height o t rc ↔ Meaning x height o t rc := by
  have n : (accounts x t o).length < 2^32 := by rw [size]; exact small
  constructor
  · intro h
    exact ⟨InvariantAmounts.offers_iff.mp h.offers,
      (InvariantEscrow.check_iff ..).mp h.escrow,FreezeLines.noXRP_iff.mp h.issue,
      FreezeLines.noDeep_iff.mp h.freeze,FreezeTransfers.check_iff.mp h.transfers,
      (InvariantCreation.check_iff n).mp h.creation,(InvariantPseudo.check_iff.mp h.pseudo).1,
      (InvariantPseudo.check_iff.mp h.pseudo).2,InvariantPseudo.deleted_iff.mp h.deleted⟩
  · intro h
    exact ⟨InvariantAmounts.offers_iff.mpr h.fair,
      (InvariantEscrow.check_iff ..).mpr h.escrows,FreezeLines.noXRP_iff.mpr h.issued,
      FreezeLines.noDeep_iff.mpr h.paired,FreezeTransfers.check_iff.mpr h.safe,
      (InvariantCreation.check_iff n).mpr h.creation,InvariantPseudo.check_iff.mpr ⟨h.roots,h.links⟩,
      InvariantPseudo.deleted_iff.mpr h.gone⟩

theorem meaning (h : Posted x (model x d i) a) :
    Meaning x d.height (obs x d i) (view x d i) a.code :=
  (equivalent (GuardRoute.retained (u := update x d) (i := i) h).size).mp (accepted h)

end XRPL.GuardView
