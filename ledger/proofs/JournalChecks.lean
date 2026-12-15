import GuardMachine
import GuardBounds
import NFTCounts
import InvariantProposal
import InvariantBook
import AmountWords
import FieldPolicy
import TokenProjection
import InvariantLoan

/-! Attach keyed observations to a single state-table journal. Selection of
    attempt, local result code and fee follows the reset/metadata routes. -/
namespace XRPL.JournalChecks
open GuardRoute (Stage applyAt install plan kept)
open InvariantView (Context Attempt inspect records changes)
open InvariantRun (InputViews)
open InvariantDispatch (Check Correct Scope)
open InvariantCommit (Posted)
open InvariantFallback (Candidate)
open SHAMap (Key)

structure Detail where
  tokens : Key → TokenProjection.Fields := fun _ => {}
  debt : Key → InvariantLoan.Fields := fun _ => {}
  claw : InvariantClaw.Env := {}
  holders : MPTHolders.Env := {}
  fields : Key → FieldPolicy.Fields := fun _ => {}
  nft : Key → NFTPage.Fields := fun _ => {}
  dex : Key → InvariantDomain.Fields := fun _ => {}
  market : InvariantDomain.Env := {}
  sponsor : Key → InvariantSponsor.Fields := fun _ => {}
  proposals : InvariantProposal.Env := {}

structure Extra extends Detail where
  freeze : FreezePolicy.Context := {}

structure Data where
  prev : GuardView.Data
  given : Stage → Detail := fun _ => {}

def Data.extra (d : Data) (s : Stage) : Extra := ⟨d.given s,(d.prev.extra s).transfers⟩

def rows {α : Type} (x : Context) (t : Attempt) (f : Key → α) :
    List (Key × InvariantCleanup.Event × α) :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (kc.1,⟨kc.2,t.lookups kc.1⟩,f kc.1)

def trees (x : Context) (t : Attempt) (o : Extra) := rows x t (fun k => (o.fields k).new)

theorem aligned {α : Type} (x : Context) (t : Attempt) (f : Key → α) :
    (rows x t f).map (fun a => a.2.1) = records x t := by
  rw [rows,List.map_map]
  rfl

theorem count {α : Type} (x : Context) (t : Attempt) (f : Key → α) :
    (rows x t f).length = (changes x t).length := by
  rw [← InvariantView.records_count,← aligned x t f,List.length_map]

theorem share (x : Context) (t : Attempt) (o : Extra) :
    (rows x t o.fields).map (fun a => (a.1,a.2.1,a.2.2.new)) = trees x t o := by
  rw [rows,List.map_map]
  rfl

def loans (x : Context) (t : Attempt) (o : Extra) :=
  rows x t (fun k => (o.fields k,o.debt k))

def clawEnv (o : Extra) := {o.claw with hash := o.proposals.hash}
def claws (x : Context) (t : Attempt) (o : Extra) := rows x t (TokenProjection.clawback ∘ o.tokens)
def balances (x : Context) (t : Attempt) (o : Extra) := rows x t (TokenProjection.balance ∘ o.tokens)
def holders (x : Context) (t : Attempt) (o : Extra) (rc : Int) : MPTHolders.Context :=
  ⟨x.rules,x.tx,rc,o.freeze,{o.holders with hash := o.proposals.hash},
   rows x t (TokenProjection.transfer ∘ o.tokens)⟩

theorem ordered {α : Type} (x : Context) (t : Attempt) (f : Key → α) :
    ((rows x t f).map Prod.fst).Nodup := by
  rw [rows,List.map_map]
  exact StateTable.event_unique ..

theorem same_entries (x : Context) (t : Attempt) (o : Extra) :
    (loans x t o).map InvariantLoan.shared = rows x t o.fields := by
  rw [loans,rows,List.map_map]
  rfl

theorem one_hash (x : Context) (t : Attempt) (o : Extra) (rc : Int) :
    (holders x t o rc).env.hash = o.proposals.hash ∧ (clawEnv o).hash = o.proposals.hash := ⟨rfl,rfl⟩

def final (x : Context) (o : Extra) (t : Attempt) (rc : Int) : Check → Option Bool
  | .ValidNFTokenPage =>
    some (NFTPage.check x.rules (rows x t o.nft))
  | .NFTokenCountTracking =>
    some (NFTCounts.check x.tx rc (rows x t o.nft))
  | .ValidClawback =>
    some (InvariantClaw.check x.rules x.tx rc (clawEnv o) (claws x t o))
  | .ValidPermissionedDomain =>
    some (InvariantDomain.check x.rules x.tx rc (rows x t o.dex))
  | .ValidPermissionedDEX =>
    some (InvariantDEX.check x.rules x.tx rc o.market (rows x t o.dex))
  | .ValidBookDirectory =>
    some (InvariantBook.check x.rules o.market (rows x t o.dex))
  | .NoModifiedUnmodifiableFields =>
    some (FieldPolicy.check x.rules (rows x t o.fields))
  | .ValidLoan =>
    some (InvariantLoan.check x.rules x.tx rc (loans x t o))
  | .ValidMPTBalanceChanges =>
    some (InvariantMPTBalance.check x.rules x.tx rc (balances x t o))
  | .ValidAmounts =>
    some (AmountWalk.check x.rules (trees x t o))
  | .ValidMPTTransfer =>
    some (MPTTransfer.check (holders x t o rc))
  | .ValidTransactionProposal =>
    some (InvariantProposal.check x.rules x.tx rc o.proposals (rows x t o.sponsor))
  | .SponsorshipOwnerCountsMatch =>
    some (InvariantSponsor.owners (rows x t o.sponsor))
  | .SponsorshipAccountCountMatchesField =>
    some (InvariantSponsor.accounts (rows x t o.sponsor))
  | k => t.remaining.finalize k

def update (x : Context) (d : Data) : GuardRoute.Update := fun s => final x (d.extra s)
def installed (x : Context) (d : Data) (i : InputViews) := install x i (update x d)
def overlay (x : Context) (d : Data) : GuardRoute.Update :=
  fun s t rc => GuardView.update x d.prev s (applyAt (update x d) s t rc) rc

def run (x : Context) (d : Data) (i : InputViews) := install x i (overlay x d)
def model (x : Context) (d : Data) (i : InputViews) := plan x i (overlay x d)
def view (x : Context) (d : Data) (i : InputViews) := kept x i (overlay x d)
def obs (x : Context) (d : Data) (i : InputViews) := d.extra (GuardRoute.round x (model x d i))

theorem layers (x : Context) (d : Data) (i : InputViews) :
    run x d i = GuardView.run x d.prev (installed x d i) := rfl

structure Checks (x : Context) (o : Extra) (t : Attempt) (rc : Int) : Prop where
  pages : NFTPage.check x.rules (rows x t o.nft) = true
  counts : NFTCounts.check x.tx rc (rows x t o.nft) = true
  claw : InvariantClaw.check x.rules x.tx rc (clawEnv o) (claws x t o) = true
  domain : InvariantDomain.check x.rules x.tx rc (rows x t o.dex) = true
  offers : InvariantDEX.check x.rules x.tx rc o.market (rows x t o.dex) = true
  books : InvariantBook.check x.rules o.market (rows x t o.dex) = true
  stable : FieldPolicy.check x.rules (rows x t o.fields) = true
  loan : InvariantLoan.check x.rules x.tx rc (loans x t o) = true
  balances : InvariantMPTBalance.check x.rules x.tx rc (balances x t o) = true
  amount : AmountWalk.check x.rules (trees x t o) = true
  token : MPTTransfer.check (holders x t o rc) = true
  proposal : InvariantProposal.check x.rules x.tx rc o.proposals (rows x t o.sponsor) = true
  owners : InvariantSponsor.owners (rows x t o.sponsor) = true
  accounts : InvariantSponsor.accounts (rows x t o.sponsor) = true

structure Meaning (x : Context) (o : Extra) (t : Attempt) (rc : Int) : Prop where
  pages : ∀ y ∈ rows x t o.nft, NFTPage.Good x.rules y
  counts : NFTCounts.Valid x.tx rc (rows x t o.nft)
  claw : InvariantClaw.Allowed x.rules x.tx rc (clawEnv o) (InvariantClaw.snapshot (claws x t o))
    (InvariantClaw.priorRows InvariantClaw.line (claws x t o)).length
    (InvariantClaw.priorRows InvariantClaw.mpt (claws x t o)).length
  domain : if InvariantDomain.fixed x.rules then
    InvariantDomain.Current x.tx rc (InvariantDomain.affected (rows x t o.dex))
    else InvariantDomain.Legacy x.tx rc (InvariantDomain.affected (rows x t o.dex))
  offers : InvariantDEX.Allowed x.rules x.tx rc o.market (rows x t o.dex)
  books : InvariantBook.enforce x.rules = true →
    ∀ y ∈ rows x t o.dex, InvariantBook.Good o.market y
  stable : FieldPolicy.active x.rules = true →
    ∀ y ∈ rows x t o.fields, FieldPolicy.Protect x.rules y
  loan : ∀ y ∈ loans x t o, InvariantLoan.Good x.rules x.tx rc y
  balances : InvariantMPTBalance.Required x.rules x.tx rc →
    InvariantMPTBalance.Good rc (balances x t o)
  amount : AmountWalk.enforce x.rules = true →
    ∀ y ∈ trees x t o, y.2.1.edit.deleted = false → AmountWalk.Valid y.2.2
  token : MPTTransfer.Valid (holders x t o rc)
  proposal : Activation.Active x.rules AmendmentTable.featureCosign.id →
    InvariantProposal.Good x.tx rc o.proposals (rows x t o.sponsor)
  owners : InvariantSponsor.OwnerOK (rows x t o.sponsor)
  accounts : InvariantSponsor.AccountOK (rows x t o.sponsor)

variable {x : Context} {d : Data} {i : InputViews} {s : Stage} {t : Attempt}
  {scope : Scope} {rc fee : Int} {a : Candidate} {o : Extra}

theorem equivalent (small : (changes x t).length < 2^32) :
    Checks x o t rc ↔ Meaning x o t rc := by
  have lineBound : (claws x t o).length < 2^32 := by rw [claws,count]; exact small
  have bound : (rows x t o.sponsor).length < 2^32 := by rw [count]; exact small
  constructor
  · intro h
    exact ⟨NFTPage.check_iff.mp h.pages,
      NFTCounts.check_iff.mp h.counts,
      (InvariantClaw.check_bounded_iff lineBound).mp h.claw,
      InvariantDomain.check_iff.mp h.domain,
      InvariantDEX.check_iff.mp h.offers,
      InvariantBook.check_iff.mp h.books,
      FieldPolicy.check_iff.mp h.stable,
      InvariantLoan.check_iff.mp h.loan,
      InvariantMPTBalance.check_iff.mp h.balances,
      AmountWalk.check_iff.mp h.amount,
      MPTTransfer.check_iff.mp h.token,
      (InvariantProposal.check_iff bound).mp h.proposal,
      InvariantSponsor.owners_iff.mp h.owners,
      InvariantSponsor.accounts_iff.mp h.accounts⟩
  · intro h
    exact ⟨NFTPage.check_iff.mpr h.pages,
      NFTCounts.check_iff.mpr h.counts,
      (InvariantClaw.check_bounded_iff lineBound).mpr h.claw,
      InvariantDomain.check_iff.mpr h.domain,
      InvariantDEX.check_iff.mpr h.offers,
      InvariantBook.check_iff.mpr h.books,
      FieldPolicy.check_iff.mpr h.stable,
      InvariantLoan.check_iff.mpr h.loan,
      InvariantMPTBalance.check_iff.mpr h.balances,
      AmountWalk.check_iff.mpr h.amount,
      MPTTransfer.check_iff.mpr h.token,
      (InvariantProposal.check_iff bound).mpr h.proposal,
      InvariantSponsor.owners_iff.mpr h.owners,
      InvariantSponsor.accounts_iff.mpr h.accounts⟩

theorem extract (ok : Correct scope (inspect x (applyAt (overlay x d) s t rc) rc fee)) :
    Checks x (d.extra s) t rc := by
  have yes : ∀ k : Check, k ≠ .transaction →
      InvariantView.finalize x (applyAt (overlay x d) s t rc) rc fee k = some true :=
    fun k hk => ok.2.2.2 k ((InvariantDispatch.selected scope k).mpr (.inl hk))
  exact ⟨Option.some.inj (yes .ValidNFTokenPage (by decide)),
    Option.some.inj (yes .NFTokenCountTracking (by decide)),
    Option.some.inj (yes .ValidClawback (by decide)),
    Option.some.inj (yes .ValidPermissionedDomain (by decide)),
    Option.some.inj (yes .ValidPermissionedDEX (by decide)),
    Option.some.inj (yes .ValidBookDirectory (by decide)),
    Option.some.inj (yes .NoModifiedUnmodifiableFields (by decide)),
    Option.some.inj (yes .ValidLoan (by decide)),
    Option.some.inj (yes .ValidMPTBalanceChanges (by decide)),
    Option.some.inj (yes .ValidAmounts (by decide)),
    Option.some.inj (yes .ValidMPTTransfer (by decide)),
    Option.some.inj (yes .ValidTransactionProposal (by decide)),
    Option.some.inj (yes .SponsorshipOwnerCountsMatch (by decide)),
    Option.some.inj (yes .SponsorshipAccountCountMatchesField (by decide))⟩

theorem accepted (h : Posted x (model x d i) a) :
    Checks x (obs x d i) (view x d i) a.code := by
  obtain ⟨_,_,good⟩ := GuardRoute.selected_pass (u := overlay x d) (i := i) h
  exact extract good

theorem meaning (h : Posted x (model x d i) a) :
    Meaning x (obs x d i) (view x d i) a.code :=
  (equivalent (GuardRoute.retained (u := overlay x d) (i := i) h).size).mp (accepted h)

theorem ready (h : Posted x (model x d i) a) :
    InvariantView.Ready x (view x d i) a.code a.fee :=
  GuardRoute.retained (u := overlay x d) (i := i) h

theorem projections {α : Type} (h : Posted x (model x d i) a)
    {k : Key} {c : Accounting.Change} (hit : GuardState.Hit x (view x d i) k c) (f : Key → α) :
    (k,⟨c,(view x d i).lookups k⟩,f k) ∈ rows x (view x d i) f := by
  have mem := (StateTable.event_iff (StateTable.covers (ready h).execution [])).mpr hit
  exact List.mem_map.mpr ⟨(k,c),mem,rfl⟩

theorem old_view (h : Posted x (model x d i) a) :
    GuardView.Meaning x d.prev.height (GuardView.obs x d.prev (installed x d i))
      (GuardView.view x d.prev (installed x d i)) a.code :=
  GuardView.meaning (d := d.prev) (i := installed x d i) h

theorem committed (go : InvariantRun.execute x (run x d i) = .applied a)
    (input : GuardBounds.Inputs x d.prev (installed x d i))
    (keys : List Key) (hd : Int) :
    let p := model x d i
    let ks := StateTable.order (InvariantCommit.support x p a ++ keys)
    let u := InvariantCommit.target x p a
    Meaning x (obs x d i) (view x d i) a.code ∧
    GuardView.Meaning x d.prev.height (GuardView.obs x d.prev (installed x d i))
      (GuardView.view x d.prev (installed x d i)) a.code ∧
    (GuardState.Sound x.base → GuardState.Sound u) ∧
    ResetSafety.Priced i.payer x.authorized a.code a.fee ∧
    StateTable.burns (InvariantCommit.operations x p a) = a.fee ∧
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state u ks (hd-a.fee)) a.fee x.authorized := by
  rw [layers] at go
  have adm := GuardBounds.admissible go input
  have h : Posted x (model x d i) a := InvariantRun.from_run adm go
  exact ⟨meaning h, old_view h, GuardState.preserve (d := d.prev) (i := installed x d i) h input.enabled,
    InvariantRun.commit adm go keys hd⟩

def machine (x : Context) (d : Data) : GuardRoute.Update := fun s t rc k =>
  let o := d.extra s
  match k with
  | .ValidAmounts => some (AmountWords.check x.rules (trees x t o))
  | .NoModifiedUnmodifiableFields => some ((rows x t o.fields).all (FieldPolicy.invoke x.rules))
  | other => update x d s t rc other

theorem equal (x : Context) (d : Data) : machine x d = update x d := by
  funext s t rc k
  cases k <;> first | rfl | exact congrArg some (AmountWords.equivalent ..) |
    exact congrArg some (FieldPolicy.all ..)

def compiled (x : Context) (d : Data) (i : InputViews) :=
  install x (install x i (machine x d)) (GuardMachine.machine x d.prev)

theorem substitute (w : GuardMachine.AllWidths x d.prev (installed x d i)) :
    compiled x d i = run x d i := by
  rw [compiled,equal,layers]
  exact GuardMachine.substitute w

theorem route (w : GuardMachine.AllWidths x d.prev (installed x d i)) :
    InvariantRun.execute x (compiled x d i) = InvariantRun.execute x (run x d i) ∧
    InvariantRun.chosen x (compiled x d i) = InvariantRun.chosen x (run x d i) := by
  rw [substitute w]
  exact ⟨rfl,rfl⟩

theorem posted (w : GuardMachine.AllWidths x d.prev (installed x d i))
    (input : GuardBounds.Inputs x d.prev (installed x d i))
    (go : InvariantRun.execute x (compiled x d i) = .applied a) :
    Posted x (model x d i) a := by
  rw [substitute w,layers] at go
  exact GuardBounds.posted go input

end XRPL.JournalChecks
