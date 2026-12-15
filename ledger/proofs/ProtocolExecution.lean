import ProtocolExact

/-! Three journals. No input callback accepting or rejecting a protocol check.
    Normal-return results and the release's trivial custom callback. -/
namespace XRPL.ProtocolExecution
open ProtocolInputs (Data earlier)
open ProtocolView (model view run compiled Width Inputs input obs)
open ProtocolExact (Journal attempt All)
open GuardRoute (Stage)
open InvariantView (Context changes records)
open InvariantFallback (Candidate)
open InvariantCommit (Posted operations support target)
open SHAMap (Key)

structure Request where
  localCode : Int
  affected : Nat
  failHard : Bool
  retry : Bool
  journal : Stage → Journal
  firstLarge : Bool
  secondLarge : Bool
  dry : Bool
  payer : ResetSafety.Input

def inputs (q : Request) : InvariantRun.InputViews :=
  ⟨q.localCode,q.affected,q.failHard,q.retry,attempt (q.journal .original),
   attempt (q.journal .soft),attempt (q.journal .large),q.firstLarge,q.secondLarge,q.dry,q.payer⟩

def execute (x : Context) (d : Data) (q : Request) :=
  InvariantRun.execute x (run x d (inputs q))

def round (x : Context) (d : Data) (q : Request) :=
  GuardRoute.round x (model x d (inputs q))

def retained (x : Context) (d : Data) (q : Request) := q.journal (round x d q)

theorem chosen (x : Context) (d : Data) (q : Request) :
    view x d (inputs q) = attempt (retained x d q) := by
  change GuardRoute.atStage (inputs q) (round x d q) = attempt (q.journal (round x d q))
  cases round x d q <;> rfl

variable {x : Context} {d : Data} {q : Request} {i : InvariantRun.InputViews} {a : Candidate}

theorem applied (pre : Inputs x d (inputs q)) (go : execute x d q = .applied a) :
    Posted x (model x d (inputs q)) a := by
  unfold execute at go
  rw [ProtocolView.layers,JournalChecks.layers] at go
  exact InvariantRun.from_run (GuardBounds.admissible go pre) go

theorem replay (pre : Inputs x d (inputs q)) (go : execute x d q = .applied a) :
    let s := round x d q
    let j := q.journal s
    All x d q.payer s (attempt j) a.code a.fee ∧
    (∀ scope, InvariantDispatch.Correct scope (ProtocolExact.pass x d q.payer s j a.code a.fee)) := by
  have h := ProtocolExact.selected_all (applied pre go)
  rw [chosen] at h
  exact ⟨h,fun _ => ProtocolExact.exact_pass.mpr h⟩

structure Basic (x : Context) (t : InvariantView.Attempt) (a : Candidate) : Prop where
  amounts : InvariantFold.verdict (changes x t) a.fee x.authorized = true
  roots : InvariantCleanup.deleteCheck x.tx a.code (records x t) = true
  clean : InvariantCleanup.cleanup x.rules (records x t) = true
  typed : (records x t).all InvariantCleanup.typeOK = true
  accepted : Accounting.accepts (changes x t) a.fee x.authorized = true

theorem basic (h : Posted x (model x d i) a) : Basic x (view x d i) a := by
  have ok := ProtocolExact.accepted_again h .protocolOnly
  obtain ⟨v,b,c,k⟩ := InvariantView.checks ok
  have good := ProtocolView.ready h
  have accepted := InvariantView.accepted (t := GuardRoute.applyAt (ProtocolView.overlay x d i.payer)
    (GuardRoute.round x (model x d i)) (attempt (ProtocolExact.strip (view x d i))) a.code)
    ⟨good.execution,good.fresh,good.size,good.fields,good.feeWidth,good.authWidth,good.policy⟩ ok
  exact ⟨v,b,c,k,accepted⟩

theorem stages (x : Context) (d : Data) (i : InvariantRun.InputViews) :
    ProtocolExact.strip (JournalChecks.view x (earlier d) (input x d i)) =
      ProtocolExact.strip (view x d i) := by
  change ProtocolExact.strip (GuardRoute.atStage (input x d i) (GuardRoute.round x (model x d i))) =
    ProtocolExact.strip (GuardRoute.atStage i (GuardRoute.round x (model x d i)))
  cases GuardRoute.round x (model x d i) <;> rfl

theorem transport {t u : InvariantView.Attempt} {o : JournalChecks.Extra} {rc : Int}
    (same : ProtocolExact.strip t = ProtocolExact.strip u)
    (h : JournalChecks.Meaning x o t rc) : JournalChecks.Meaning x o u rc := by
  cases t; cases u; simp [ProtocolExact.strip] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  exact ⟨h.pages,h.counts,h.claw,h.domain,h.offers,h.books,h.stable,h.loan,h.balances,h.amount,
    h.token,h.proposal,h.owners,h.accounts⟩

structure Certificate (x : Context) (d : Data) (i : InvariantRun.InputViews)
    (a : Candidate) (keys : List Key) (hd : Int) : Prop where
  selected : Posted x (model x d i) a
  votes : All x d i.payer (GuardRoute.round x (model x d i)) (view x d i) a.code a.fee
  six : Basic x (view x d i) a
  eight : GuardView.Meaning x (earlier d).prev.height
    (GuardView.obs x (earlier d).prev (JournalChecks.installed x (earlier d) (input x d i)))
    (GuardView.view x (earlier d).prev (JournalChecks.installed x (earlier d) (input x d i))) a.code
  fourteen : JournalChecks.Meaning x (obs x d i).prev (view x d i) a.code
  five : ProtocolView.Meaning x (obs x d i) (view x d i) a.code
  preserve : GuardState.Sound x.base → GuardState.Sound (target x (model x d i) a)
  priced : ResetSafety.Priced i.payer x.authorized a.code a.fee
  burn : StateTable.burns (operations x (model x d i) a) = a.fee
  commit :
    let p := model x d i
    let ks := StateTable.order (support x p a ++ keys)
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state (target x p a) ks (hd-a.fee)) a.fee x.authorized

theorem certified (pre : Inputs x d i) (go : InvariantRun.execute x (run x d i) = .applied a)
    (keys : List Key) (hd : Int) : Certificate x d i a keys hd := by
  rw [ProtocolView.layers] at go
  obtain ⟨j,g,s,p,b,c⟩ := JournalChecks.committed go pre keys hd
  rw [JournalChecks.layers] at go
  have h : Posted x (model x d i) a := InvariantRun.from_run (GuardBounds.admissible go pre) go
  exact ⟨h,ProtocolExact.selected_all h,basic h,g,transport (stages x d i) j,ProtocolView.meaning h,s,p,b,c⟩

theorem successful (pre : Inputs x d (inputs q)) (go : execute x d q = .applied a)
    (keys : List Key) (hd : Int) : Certificate x d (inputs q) a keys hd :=
  certified pre go keys hd

theorem compiled_success (w : Width x d i) (pre : Inputs x d i)
    (go : InvariantRun.execute x (compiled x d i) = .applied a)
    (keys : List Key) (hd : Int) : Certificate x d i a keys hd := by
  rw [ProtocolView.substitute w] at go
  exact certified pre go keys hd

end XRPL.ProtocolExecution
