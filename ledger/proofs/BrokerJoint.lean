import ProtocolView
import BrokerHistory

/-! Lift the broker, loan and immutable-field checks to the journal retained by
    a posted full protocol decision. Each declaration uses the chosen attempt. -/
namespace XRPL.BrokerJoint
open ProtocolView (model overlay obs view)
open ProtocolInputs (Data brokers broker_entries)
open InvariantView (Context)
open InvariantRun (InputViews)
open InvariantCommit (Posted target)
open InvariantFallback (Candidate)
open InvariantBroker (Env Row)
open BrokerVisit (key tag prior final before Removed)
open BrokerAssets (vaultRef sequenceNo)
open FieldPolicy (active v11 v12)
open AmountWalk (Tree)
open SHAMap (Key)

def env (x : Context) (d : Data) (i : InputViews) := (obs x d i).raw.brokers
def rows (x : Context) (d : Data) (i : InputViews) := brokers x (view x d i) (obs x d i)
def loan (x : Context) (d : Data) (i : InputViews) (y : Row) : InvariantLoan.Row :=
  (y.1,y.2.1,y.2.2.1,(obs x d i).prev.debt y.1)

def reference (t : Tree) := LoanSchedule.index t FixedTable.sfLoanBrokerID

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate} {y z : Row}

theorem loan_rows (x : Context) (d : Data) (i : InputViews) :
    (rows x d i).map (loan x d i) =
      JournalChecks.loans x (view x d i) (obs x d i).prev := by
  rw [rows,brokers,JournalChecks.rows,List.map_map]
  rfl

def Earlier (x : Context) (o : ProtocolInputs.Extra) (t : InvariantView.Attempt) (rc : Int) :=
  InvariantLoan.check x.rules x.tx rc (JournalChecks.loans x t o.prev) = true ∧
  FieldPolicy.check x.rules (JournalChecks.rows x t o.prev.fields) = true

theorem earlier {s : GuardRoute.Stage} {t : InvariantView.Attempt}
    {p : ResetSafety.Input} {rc fee : Int} {scope : InvariantDispatch.Scope}
    (pass : InvariantDispatch.Correct scope
      (InvariantView.inspect x (GuardRoute.applyAt (overlay x d p) s t rc) rc fee)) :
    Earlier x (ProtocolInputs.data d p s) t rc := by
  let u := GuardRoute.applyAt (ProtocolView.update x d p) s t rc
  have ok : JournalChecks.Checks x (ProtocolInputs.data d p s).prev u rc :=
    JournalChecks.extract (x := x) (t := u) (d := ProtocolInputs.earlier d) (s := s) pass
  exact ⟨ok.loan,ok.stable⟩

theorem earlier_pass (h : Posted x (model x d i) a) :
    Earlier x (obs x d i) (view x d i) a.code := by
  obtain ⟨_,_,pass⟩ := GuardRoute.selected_pass (u := overlay x d i.payer) (i := i) h
  exact earlier pass

theorem loans (h : Posted x (model x d i) a) :
    InvariantLoan.check x.rules x.tx a.code ((rows x d i).map (loan x d i)) = true := by
  rw [loan_rows]
  exact (earlier_pass h).1

theorem immutable (h : Posted x (model x d i) a) :
    FieldPolicy.check x.rules ((rows x d i).map InvariantBroker.shared) = true := by
  rw [rows,broker_entries]
  exact (earlier_pass h).2

theorem typed (h : Posted x (model x d i) a) (m : y ∈ rows x d i) :
    InvariantCleanup.typeOK y.2.1 = true := by
  obtain ⟨_,_,pass⟩ := GuardRoute.selected_pass (u := overlay x d i.payer) (i := i) h
  have all : (InvariantView.records x (view x d i)).all InvariantCleanup.typeOK = true :=
    (InvariantView.checks pass).2.2.2
  apply List.all_eq_true.mp all
  rw [← JournalChecks.aligned x (view x d i)
    (fun k => ((obs x d i).prev.fields k,ProtocolInputs.brokerFields (obs x d i) k))]
  exact List.mem_map_of_mem m

theorem unique (x : Context) (d : Data) (i : InputViews) : ((rows x d i).map Prod.fst).Nodup :=
  (ProtocolInputs.keys x (view x d i) (obs x d i)).2.2.2

theorem posted_view (h : Posted x (model x d i) a) :
    target x (model x d i) a = StateTable.result x.base (view x d i).table := by
  unfold target InvariantCommit.outgoing model
  rw [GuardRoute.identify (u := overlay x d i.payer) (i := i) h]
  rfl

theorem images (h : Posted x (model x d i) a) (mem : y ∈ rows x d i) :
    y.2.1.edit.before = x.base y.1 ∧
      Accounting.liveAfter y.2.1.edit = target x (model x d i) a y.1 := by
  rw [posted_view h]
  have ready := ProtocolView.ready h
  obtain ⟨⟨k,c⟩,m,rfl⟩ := List.mem_map.mp mem
  have hit := (StateTable.event_iff (StateTable.covers ready.execution [])).mp m
  obtain ⟨pre,post,_⟩ := StateCell.before_entry ((StateTable.run_valid ready.execution).1 k) hit
  exact ⟨pre,post⟩

theorem erase_result (h : Posted x (model x d i) a) (mem : y ∈ rows x d i)
    (gone : Removed y) : target x (model x d i) a y.1 = none := by
  rw [← (images h mem).2,Accounting.liveAfter,gone.1]; rfl

theorem erased (h : Posted x (model x d i) a) (modern : v11 x.rules = true)
    (mem : y ∈ rows x d i) (gone : Removed y) :
    (rows x d i).filter BrokerVisit.removed = [y] ∧
    BrokerPolicy.MayRemove x.tx (env x d i) (prior y) ∧
    BrokerPolicy.Sound x.rules x.tx (env x d i) (some (prior y)) (final y) :=
  ⟨InvariantBroker.only_deletion (ProtocolView.meaning h).broker modern mem gone,
    InvariantBroker.both_states (ProtocolView.meaning h).broker modern (unique ..) mem gone
      (typed h mem)⟩

theorem direct (h : Posted x (model x d i) a) (mem : y ∈ rows x d i)
    (kind : tag y = 136) :
    BrokerPolicy.Sound x.rules x.tx (env x d i) (before y) (final y) :=
  InvariantBroker.directly_checked (ProtocolView.meaning h).broker (unique ..) mem kind

theorem valid_loan (h : Posted x (model x d i) a) (modern : v11 x.rules = true)
    (mem : z ∈ rows x d i) (live : InvariantLoan.Retained (loan x d i z)) :
    ∃ t v, (env x d i).broker (reference (final z)) = some t ∧
      (env x d i).vault (vaultRef t) = some v ∧
      LoanValues.Margin (InvariantLoan.numbers (loan x d i z)) (final z) v.asset := by
  obtain ⟨v,⟨t,b,w⟩,margin⟩ :=
    (InvariantLoan.strict_entry (loans h) modern (List.mem_map_of_mem mem) live).lender
  exact ⟨t,v,b,w,margin⟩

theorem separate (h : Posted x (model x d i) a) (modern : v11 x.rules = true)
    (mem : y ∈ rows x d i) (gone : Removed y) (other : z ∈ rows x d i) :
    ¬InvariantLoan.Removed (loan x d i z) ∧
      (InvariantLoan.Retained (loan x d i z) → z.2.1.edit.before ≠ none) := by
  have type := (erased h modern mem gone).2.1.1
  have hit := List.mem_map_of_mem (f := loan x d i) other
  constructor
  · intro del
    cases type.symm.trans (InvariantLoan.delete_only (loans h) modern hit del)
  · intro live
    apply (InvariantLoan.prior_iff (x := loan x d i z)).mp
    cases q : InvariantLoan.prior (loan x d i z)
    · cases type.symm.trans (InvariantLoan.create_only (loans h) modern hit live q)
    · rfl

theorem stable (h : Posted x (model x d i) a) (onRule : active x.rules = true)
    (mem : z ∈ rows x d i) (live : z.2.1.edit.deleted = false)
    (existsOld : z.2.1.edit.before ≠ none) :
    FieldPolicy.Stable x.rules (tag z) (prior z) (final z) := by
  have test : FieldPolicy.includeRow (InvariantBroker.shared z) = true := by
    cases p : z.2.1.edit.before <;>
      simp [FieldPolicy.includeRow,InvariantBroker.shared,live,p] at existsOld ⊢
  exact FieldPolicy.check_iff.mp (immutable h) onRule _ (List.mem_map_of_mem mem) test

theorem same_reference (h : Posted x (model x d i) a) (onRule : active x.rules = true)
    (mem : z ∈ rows x d i) (live : InvariantLoan.Retained (loan x d i z))
    (existsOld : z.2.1.edit.before ≠ none) : reference (prior z) = reference (final z) := by
  have stable := stable h onRule mem live.1 existsOld
  have kind : tag z = 137 := live.2
  rw [kind] at stable
  have eq := stable.1 FixedTable.sfLoanBrokerID
    (by simp [FieldPolicy.required,FixedTable.loan])
  rw [reference,LoanSchedule.index,eq]
  rfl

/-- Minimal lookup coherence at absent keys, stated separately from Posted. -/
def NoGhost (x : Context) (d : Data) (i : InputViews) (a : Candidate) :=
  ∀ k, target x (model x d i) a k = none → (env x d i).broker (NFTLayout.key k) = none

theorem no_reference (h : Posted x (model x d i) a) (modern : v11 x.rules = true)
    (onRule : active x.rules = true) (consistent : NoGhost x d i a)
    (mem : y ∈ rows x d i) (gone : Removed y) (other : z ∈ rows x d i)
    (live : InvariantLoan.Retained (loan x d i z)) :
    reference (prior z) ≠ key y ∧ reference (final z) ≠ key y := by
  have present := (separate h modern mem gone other).2 live
  rw [same_reference h onRule other live present]
  obtain ⟨_,_,lookup,_⟩ := valid_loan h modern other live
  have absent : (env x d i).broker (key y) = none :=
    consistent y.1 (erase_result h mem gone)
  have ne : reference (final z) ≠ key y := by
    intro eq
    rw [eq,absent] at lookup
    cases lookup
  exact ⟨ne,ne⟩

theorem common_vault (h : Posted x (model x d i) a) (modern : v11 x.rules = true)
    (mem : y ∈ rows x d i) (broker : tag y = 136) (other : z ∈ rows x d i)
    (live : InvariantLoan.Retained (loan x d i z)) (link : reference (final z) = key y)
    (read : (env x d i).broker (key y) = some (final y)) :
    ∃ v, (env x d i).vault (vaultRef (final y)) = some v ∧
      LoanValues.Margin (InvariantLoan.numbers (loan x d i z)) (final z) v.asset ∧
      BrokerPolicy.Covered x.rules x.tx (BrokerScale.cover (env x d i).math (final y))
        (BrokerAssets.holds x.rules (env x d i).holdings (BrokerAssets.accountID (final y)) v) := by
  obtain ⟨t,v,lookup,vault,margin⟩ := valid_loan h modern other live
  rw [link,read] at lookup
  cases lookup
  exact ⟨v,vault,margin,BrokerPolicy.cover_bounds (direct h mem broker) vault⟩

theorem compiled_erase (w : ProtocolView.Width x d i) (input : ProtocolView.Inputs x d i)
    (go : InvariantRun.execute x (ProtocolView.compiled x d i) = .applied a)
    (modern : v11 x.rules = true) (mem : y ∈ rows x d i) (gone : Removed y) :
    x.tx = 75 ∧ target x (model x d i) a y.1 = none ∧
    (rows x d i).filter BrokerVisit.removed = [y] ∧
    BrokerAssets.owners (prior y) = 0 ∧ BrokerPolicy.Cleared (env x d i) (prior y) ∧
    BrokerPolicy.Sound x.rules x.tx (env x d i) (some (prior y)) (final y) := by
  have h := ProtocolView.posted w input go
  obtain ⟨one,⟨typ,zero,dust⟩,sound⟩ := erased h modern mem gone
  exact ⟨typ,erase_result h mem gone,one,zero,dust,sound⟩

theorem retained_edit (h : Posted x (model x d i) a) (mem : y ∈ rows x d i)
    (kind : tag y = 136) (live : y.2.1.edit.deleted = false) (old : x.base y.1 ≠ none) :
    BrokerHistory.Edit x.rules y.1 (prior y) (final y) := by
  have present : y.2.1.edit.before ≠ none := by rw [(images h mem).1]; exact old
  exact ⟨x.tx,a.code,env x d i,rows x d i,y,unique ..,mem,rfl,kind,live,present,rfl,rfl,
    (ProtocolView.accepted h).broker,immutable h⟩

/-- A chain of posted edits of one retained key. Successive attempts use the
    committed base and the previous decoded broker image. The index counts
    strict changes, allowing steps that leave the sequence unchanged. -/
inductive Trace (r : Activation.Rules) (k : Key) :
    StateTable.Base → Tree → StateTable.Base → Tree → Nat → Prop where
  | nil (b : StateTable.Base) (t : Tree) : Trace r k b t b t 0
  | step {x : Context} {d : Data} {i : InputViews} {a : Candidate} {y : Row}
      {base : StateTable.Base} {t : Tree} {n : Nat}
      (posted : Posted x (model x d i) a) (same : x.rules = r)
      (member : y ∈ rows x d i) (atKey : y.1 = k) (kind : tag y = 136)
      (retained : y.2.1.edit.deleted = false) (existed : x.base k ≠ none)
      (tail : Trace r k (target x (model x d i) a) (final y) base t n) :
      Trace r k x.base (prior y) base t
        ((if sequenceNo (prior y) = sequenceNo (final y) then 0 else 1) + n)

variable {r : Activation.Rules} {k : Key} {b c : StateTable.Base} {s t : Tree} {n : Nat}

theorem history (trace : Trace r k b s c t n) : BrokerHistory.History r k s t n := by
  induction trace with
  | nil => exact .nil _
  | step posted same member atKey kind retained existed _ ih =>
    exact .cons (same ▸ atKey ▸ retained_edit posted member kind retained (atKey ▸ existed)) ih

theorem bound (trace : Trace r k b s c t n) :
    (sequenceNo s).toNat + n ≤ (sequenceNo t).toNat ∧ (sequenceNo s).toNat + n < 2^32 :=
  BrokerHistory.budget (history trace)

theorem fixed (trace : Trace r k b s c t n) (onRule : active r = true) :
    BrokerAssets.accountID s = BrokerAssets.accountID t ∧ vaultRef s = vaultRef t ∧
      (v12 r = true → FieldPolicy.flags s = FieldPolicy.flags t) :=
  BrokerHistory.identity onRule (history trace)

theorem public_broker (trace : Trace r k b s c t n) (onRule : active r = true)
    (modern : v12 r = true) (public : FieldPolicy.flags s = 0)
    (clean : BrokerAssets.domain s = none) :
    FieldPolicy.flags t = 0 ∧ BrokerAssets.domain t = none :=
  BrokerHistory.public_stays onRule modern (history trace) public clean

end XRPL.BrokerJoint
