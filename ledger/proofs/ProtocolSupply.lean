import ProtocolView
import MPTCombined

/-! Carry the two new MPT checks through selection of the retained journal
    in the full dispatch. The earlier public deletion premise is reduced
    to an explicit requirement on outstanding amounts and locks. -/
namespace XRPL.ProtocolSupply
open ProtocolInputs (Data earlier tokens same_tokens)
open ProtocolView (model view obs input compiled Width Inputs posted)
open InvariantView (Context)
open InvariantRun (InputViews)
open InvariantFallback (Candidate)
open InvariantCommit (Posted target)
open MPTFacts (post new newToken newIssue deleted held modern)
open MPTConservation (State combined Frame Addressed Valid Erased Conserves)
open InvariantMPTBalance (Required)
open SHAMap (Key)

def selected (x : Context) (d : Data) (i : InputViews) := tokens x (view x d i) (obs x d i)
def ledger (x : Context) (d : Data) (i : InputViews) :=
  (selected x d i).map MPTFacts.balance

theorem same (x : Context) (d : Data) (i : InputViews) :
    ledger x d i = JournalSupply.ledger x (earlier d) (input x d i) := by
  apply Eq.trans (show ledger x d i = JournalChecks.balances x (view x d i) (obs x d i).prev from
    (same_tokens x (view x d i) (obs x d i)).1)
  change JournalChecks.balances x (GuardRoute.atStage i (GuardRoute.round x (model x d i)))
      ((earlier d).extra (GuardRoute.round x (model x d i))) =
    JournalChecks.balances x (GuardRoute.atStage (input x d i) (GuardRoute.round x (model x d i)))
      ((earlier d).extra (GuardRoute.round x (model x d i)))
  cases GuardRoute.round x (model x d i) <;> rfl

structure Clearance (x : Context) (d : Data) (i : InputViews) : Prop where
  fix : modern x.rules = true
  outstanding : ∀ v ∈ selected x d i, deleted v = true → newIssue v = true →
    (post v).side.outstanding = 0
  locks : ∀ v ∈ selected x d i, deleted v = true → newToken v = true →
    (post v).side.locked.getD 0 = 0

structure Projection (x : Context) (d : Data) (i : InputViews) (f : State) : Prop
    extends Clearance x d i where
  addressed : Addressed (ProtocolInputs.hash (obs x d i)) (ledger x d i)
  frame : Frame f (ledger x d i)
  valid : Valid (combined f (ledger x d i) false)

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate} {f : State}

theorem clearance (h : Posted x (model x d i) a) (zero : Clearance x d i) :
    Erased (ledger x d i) :=
  JointMPT.clearance (ProtocolView.meaning h).issue zero.fix zero.outstanding zero.locks

theorem release (h : Posted x (model x d i) a) (extra : Projection x d i f) :
    JournalSupply.Inputs x (earlier d) (input x d i) f := by
  constructor
  · rw [← same]; exact clearance h extra.toClearance
  · rw [← same]; exact extra.addressed
  · rw [← same]; exact extra.frame
  · rw [← same]; exact extra.valid

theorem unique (extra : Projection x d i f) :
    MPTConservation.Unique (MPTRows.observations (selected x d i)) := by
  apply MPTConservation.unique extra.addressed
  rw [same]
  exact JournalChecks.ordered ..

theorem publicPass (h : Posted x (model x d i) a) :
    InvariantMPTBalance.check x.rules x.tx a.code (ledger x d i) = true := by
  rw [same]
  exact (JournalChecks.accepted (d := earlier d) (i := input x d i) h).balances

theorem arithmetic (h : Posted x (model x d i) a) (must : Required x.rules x.tx a.code)
    (extra : Projection x d i f) :
    MPTArithmetic.finite x.rules x.tx a.code (ledger x d i) = some true ∧
    MPTSecretFinite.finite x.rules x.tx a.code (obs x d i).raw.tokens (selected x d i) =
      some true := by
  have p := JournalSupply.preserved (d := earlier d) (i := input x d i) h must (release h extra)
  change Valid (combined f _ true) ∧ _ at p
  rw [← same] at p
  refine ⟨p.2.2.1,?_⟩
  apply MPTSecretFinite.sufficient _ (ProtocolView.accepted h).confidential
  apply MPTRows.all_bounds (unique extra)
  intro k t
  have v : Valid (combined f (ledger x d i) t) := by
    cases t
    · exact extra.valid
    · exact p.1
  have le := Int.le_trans (v k).2.1 (v k).2.2
  rw [(MPTConservation.restored (clearance h extra.toClearance) (unique extra) f k t).1] at le
  have bound := extra.frame.nonnegative k
  unfold MPTRows.observations
  unfold ledger at le
  omega

theorem joint (width : Width x d i) (inputs : Inputs x d i)
    (go : InvariantRun.execute x (compiled x d i) = .applied a)
    (must : Required x.rules x.tx a.code) (extra : Projection x d i f)
    (keys : List Key) (hd : Int) :
    let p := model x d i
    let rs := ledger x d i
    let ks := StateTable.order (InvariantCommit.support x p a ++ keys)
    Valid (combined f rs true) ∧ Conserves a.code (combined f rs false) (combined f rs true) ∧
    MPTArithmetic.finite x.rules x.tx a.code rs = some true ∧
    MPTSecretFinite.finite x.rules x.tx a.code (obs x d i).raw.tokens (selected x d i) = some true ∧
    ResetSafety.Priced i.payer x.authorized a.code a.fee ∧
    StateTable.burns (InvariantCommit.operations x p a) = a.fee ∧
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state (target x p a) ks (hd-a.fee)) a.fee x.authorized := by
  have h := posted width inputs go
  have check := arithmetic h must extra
  obtain ⟨next,frame,price⟩ := JournalSupply.joint (d := earlier d) (i := input x d i)
    width inputs go must (release h extra) keys hd
  rw [← same] at next frame
  exact ⟨next,frame,check.1,check.2,price⟩

/-- Ordinary and confidential families can both be composed with XRP if
    the relevant additional premises for aggregate token state are met. -/
def journal (x : Context) (d : Data) (i : InputViews) (a : Candidate) (z : MPTCombined.State) :
    MPTCombined.Journal :=
  ⟨x.rules,x.tx,a.code,(obs x d i).raw.tokens,selected x d i,z⟩

structure Full (x : Context) (d : Data) (i : InputViews) (a : Candidate) (z : MPTCombined.State) :
    Prop extends Projection x d i z.values where
  path : MPTCombined.Path x.rules x.tx a.code (obs x d i).raw.tokens (selected x d i)
  untouched : ∀ k, 0 ≤ z.confidential k
  coaFits : MPTCombined.FitsCOA (MPTSecretScan.items (selected x d i))
  erasedCOA : ∀ u ∈ selected x d i, deleted u = true → newIssue u = true →
    held (new u).toIssuance = 0
  covered : ∀ k, 0 ≤ MPTCombined.residual (MPTCombined.before (journal x d i a z)) k

variable {z : MPTCombined.State}

theorem admitted (h : Posted x (model x d i) a) (extra : Full x d i a z) :
    MPTCombined.Applied (journal x d i a z) := by
  have checks := ProtocolView.accepted h
  have size : (selected x d i).length < 2^32 := by
    rw [selected,tokens,JournalChecks.count]; exact (ProtocolView.ready h).size
  exact ⟨size,extra.fix,checks.issue,checks.confidential,publicPass h,extra.path,
    unique extra.toProjection,extra.frame,extra.untouched,extra.coaFits,
    extra.outstanding,extra.locks,extra.erasedCOA⟩

theorem initial (extra : Full x d i a z) :
    MPTCombined.Sound (MPTCombined.before (journal x d i a z)) :=
  ⟨extra.valid,fun k => ⟨Int.add_nonneg (extra.untouched k) (MPTCombined.coa_nonnegative ..),
    extra.covered k⟩⟩

theorem full (width : Width x d i) (inputs : Inputs x d i)
    (go : InvariantRun.execute x (compiled x d i) = .applied a)
    (extra : Full x d i a z) (keys : List Key) (hd : Int) :
    let p := model x d i
    let j := journal x d i a z
    let ks := StateTable.order (InvariantCommit.support x p a ++ keys)
    MPTCombined.Sound (MPTCombined.after j) ∧ MPTCombined.Finite j ∧
    (∀ k, MPTCombined.residual (MPTCombined.after j) k =
      MPTCombined.residual (MPTCombined.before j) k) ∧
    ResetSafety.Priced i.payer x.authorized a.code a.fee ∧
    StateTable.burns (InvariantCommit.operations x p a) = a.fee ∧
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state (target x p a) ks (hd-a.fee)) a.fee x.authorized := by
  have choice := posted width inputs go
  have ok := admitted choice extra
  have start := initial extra
  rw [ProtocolView.substitute width,ProtocolView.layers] at go
  have monetary := (JournalChecks.committed (d := earlier d) (i := input x d i)
    go inputs keys hd).2.2.2
  exact ⟨MPTCombined.preserves ok start,MPTCombined.checked ok start,
    MPTCombined.conserved ok,monetary⟩

end XRPL.ProtocolSupply
