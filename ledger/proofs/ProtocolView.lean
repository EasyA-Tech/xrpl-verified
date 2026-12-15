import ProtocolInputs

/-! The last five check branches. All 33 protocol verdicts now come
    from the journal and its typed observations. -/
namespace XRPL.ProtocolView
open ProtocolInputs
open GuardRoute (Stage applyAt install plan kept)
open InvariantView (Context Attempt inspect records changes)
open InvariantRun (InputViews)
open InvariantDispatch (Check Correct Scope)
open InvariantCommit (Posted)
open InvariantFallback (Candidate)
open SHAMap (Key)

def final (x : Context) (o : Extra) (t : Attempt) (rc : Int) : Check → Option Bool
  | .ValidMPTIssuance => some (JointMPT.issue x.rules x.tx rc o.raw.tokens (tokens x t o))
  | .ValidAMM => some (InvariantAMM.check x.rules x.tx rc (pool o) (pools x t o))
  | .ValidLoanBroker => some (InvariantBroker.check x.rules x.tx rc o.raw.brokers (brokers x t o))
  | .ValidVault => some (InvariantVault.check (vault x o) rc (vaults x t o))
  | .ValidConfidentialMPToken =>
    some (JointMPT.confidential x.rules x.tx rc o.raw.tokens (tokens x t o))
  | k => t.remaining.finalize k

def update (x : Context) (d : Data) (p : ResetSafety.Input) : GuardRoute.Update :=
  fun s => final x (data d p s)

def overlay (x : Context) (d : Data) (p : ResetSafety.Input) : GuardRoute.Update :=
  fun s t rc => JournalChecks.overlay x (earlier d) s (applyAt (update x d p) s t rc) rc

def input (x : Context) (d : Data) (i : InputViews) := install x i (update x d i.payer)
def run (x : Context) (d : Data) (i : InputViews) := install x i (overlay x d i.payer)
def model (x : Context) (d : Data) (i : InputViews) := plan x i (overlay x d i.payer)
def view (x : Context) (d : Data) (i : InputViews) := kept x i (overlay x d i.payer)
def obs (x : Context) (d : Data) (i : InputViews) :=
  data d i.payer (GuardRoute.round x (model x d i))

theorem layers (x : Context) (d : Data) (i : InputViews) :
    run x d i = JournalChecks.run x (earlier d) (input x d i) := rfl

theorem plans (x : Context) (d : Data) (i : InputViews) :
    model x d i = JournalChecks.model x (earlier d) (input x d i) := rfl

structure Checks (x : Context) (o : Extra) (t : Attempt) (rc : Int) : Prop where
  issue : JointMPT.issue x.rules x.tx rc o.raw.tokens (tokens x t o) = true
  amm : InvariantAMM.check x.rules x.tx rc (pool o) (pools x t o) = true
  broker : InvariantBroker.check x.rules x.tx rc o.raw.brokers (brokers x t o) = true
  vaultCheck : InvariantVault.check (vault x o) rc (vaults x t o) = true
  confidential : JointMPT.confidential x.rules x.tx rc o.raw.tokens (tokens x t o) = true

structure Meaning (x : Context) (o : Extra) (t : Attempt) (rc : Int) : Prop where
  issue : JointMPT.IssueOK x.rules x.tx rc o.raw.tokens (tokens x t o)
  amm : InvariantAMM.Accepts x.rules x.tx rc (pool o) (pools x t o)
  broker : InvariantBroker.Valid x.rules x.tx o.raw.brokers (brokers x t o)
  vaultCheck : InvariantVault.Valid (vault x o) rc (vaults x t o)
  confidential : JointMPT.ConfidentialOK x.rules x.tx rc o.raw.tokens (tokens x t o)

variable {x : Context} {d : Data} {i : InputViews} {s : Stage} {t : Attempt}
  {scope : Scope} {rc fee : Int} {a : Candidate} {o : Extra} {p : ResetSafety.Input}

theorem equivalent (small : (changes x t).length < 2^32) :
    Checks x o t rc ↔ Meaning x o t rc := by
  have size : (tokens x t o).length < 2^32 := by rw [tokens,JournalChecks.count]; exact small
  constructor
  · intro h
    exact ⟨(JointMPT.issue_iff size).mp h.issue,InvariantAMM.check_iff.mp h.amm,
      InvariantBroker.check_iff.mp h.broker,InvariantVault.check_iff.mp h.vaultCheck,
      JointMPT.confidential_iff.mp h.confidential⟩
  intro h
  exact ⟨(JointMPT.issue_iff size).mpr h.issue,InvariantAMM.check_iff.mpr h.amm,
    InvariantBroker.check_iff.mpr h.broker,InvariantVault.check_iff.mpr h.vaultCheck,
    JointMPT.confidential_iff.mpr h.confidential⟩

theorem extract (ok : Correct scope (inspect x (applyAt (overlay x d p) s t rc) rc fee)) :
    Checks x (data d p s) t rc := by
  have yes : ∀ k : Check, k ≠ .transaction →
      InvariantView.finalize x (applyAt (overlay x d p) s t rc) rc fee k = some true :=
    fun k hk => ok.2.2.2 k ((InvariantDispatch.selected scope k).mpr (.inl hk))
  exact ⟨Option.some.inj (yes .ValidMPTIssuance (by decide)),
    Option.some.inj (yes .ValidAMM (by decide)),
    Option.some.inj (yes .ValidLoanBroker (by decide)),
    Option.some.inj (yes .ValidVault (by decide)),
    Option.some.inj (yes .ValidConfidentialMPToken (by decide))⟩

theorem accepted (h : Posted x (model x d i) a) :
    Checks x (obs x d i) (view x d i) a.code := by
  obtain ⟨_,_,good⟩ := GuardRoute.selected_pass (u := overlay x d i.payer) (i := i) h
  exact extract good

theorem ready (h : Posted x (model x d i) a) :
    InvariantView.Ready x (view x d i) a.code a.fee :=
  GuardRoute.retained (u := overlay x d i.payer) (i := i) h

theorem meaning (h : Posted x (model x d i) a) :
    Meaning x (obs x d i) (view x d i) a.code :=
  (equivalent (ready h).size).mp (accepted h)

theorem price (h : Posted x (model x d i) a) :
    ResetSafety.Priced i.payer x.authorized a.code a.fee :=
  InvariantRun.price (i := run x d i) h.applied

/-- The only fee-dependent finalizer in the new group skips all
    non-successful results. Success uses the unreduced authorization. -/
theorem fee_exact (h : Posted x (model x d i) a) :
    let v := vault x (obs x d i)
    InvariantVault.check {v with fee := a.fee} a.code
      (vaults x (view x d i) (obs x d i)) = true := by
  rcases price h with ⟨_,eq⟩|⟨claim,_,_⟩
  · rw [eq]; exact (accepted h).vaultCheck
  exact InvariantVault.failed (by omega)

def compiled (x : Context) (d : Data) (i : InputViews) :=
  JournalChecks.compiled x (earlier d) (input x d i)

def Width (x : Context) (d : Data) (i : InputViews) :=
  GuardMachine.AllWidths x (earlier d).prev (JournalChecks.installed x (earlier d) (input x d i))

def Inputs (x : Context) (d : Data) (i : InputViews) :=
  GuardBounds.Inputs x (earlier d).prev (JournalChecks.installed x (earlier d) (input x d i))

theorem substitute (h : Width x d i) : compiled x d i = run x d i := by
  rw [compiled,layers]; exact JournalChecks.substitute h

theorem posted (w : Width x d i) (inp : Inputs x d i)
    (go : InvariantRun.execute x (compiled x d i) = .applied a) : Posted x (model x d i) a := by
  rw [plans]
  exact JournalChecks.posted (i := input x d i) (d := earlier d) w inp go

end XRPL.ProtocolView
