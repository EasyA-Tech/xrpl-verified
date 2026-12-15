import InvariantRun

/-! Synthetic two-account attempt histories. The typed changes and the
    first six invariant decisions are computed. Other observations are inputs. -/
namespace XRPL.InvariantExample
open InvariantView (Context Attempt changes Ready)
open InvariantCommit (Plan Posted operations target selected result config History support)
open InvariantFallback (Candidate)
open StateTable (Base Command)
open SHAMap (Key)

def sender : Key := fun _ => 1
def receiver : Key := fun _ => 2

def start : Base := fun k =>
  if TreeUpdate.sameKey k sender then some (.account 100)
  else if TreeUpdate.sameKey k receiver then some (.account 20) else none

def ctx (b : Base) : Context := ⟨b,0,⟨[],[]⟩,2⟩

def edit (k : Key) (n : Int) : Command := .atKey k (.replace ⟨1,.account n⟩)

def view (b : Base) (ops : List Command) : Attempt :=
  ⟨ops,(StateTable.run b ops).getD StateTable.initial,fun _ => {},{entries := 0}⟩

def plan (b : Base) (ops : List Command) (feeBalance : Int) (first second : Bool) : Plan :=
  let retry : InvariantCommit.Retry := ⟨0,2,view b [edit sender feeBalance]⟩
  ⟨⟨0,2,true⟩,view b ops,retry,retry,first,second,false⟩

def pay := plan start [edit receiver 40,edit sender 78] 98 false false
def one : Candidate := ⟨0,2,some .full,(config (ctx start) pay).tests⟩
def middle := StateTable.result start pay.original.table
def retry := plan middle [edit sender 77] 76 true false
def two : Candidate := ⟨145,2,some .protocolOnly,(config (ctx middle) retry).metadataReset.tests⟩
def failed := {retry with secondLarge := true}
def last := StateTable.result middle retry.metadata.view.table

set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

theorem hit (b : Base) (ops : List Command) (someResult : (StateTable.run b ops).isSome = true) :
    StateTable.run b ops = some (view b ops).table := by
  unfold view
  cases eq : StateTable.run b ops <;> simp [eq] at someResult ⊢

theorem first_keys : StateTable.domain pay.original.ops [] = [sender,receiver] := by
  refine StateJournal.strict_ext StateTable.rank _ _ (StateTable.ascending _) ?_ ?_
  · decide
  · intro k
    simp [StateTable.mem_domain,pay,plan,view,edit,StateTable.touched,or_comm]

theorem first_ok : InvariantDispatch.check .full 0 (config (ctx start) pay).tests = 0 := by
  change InvariantDispatch.check .full 0 (InvariantView.inspect (ctx start) pay.original 0 2) = 0
  delta InvariantView.inspect InvariantView.finalize InvariantView.records changes
  rw [first_keys]
  decide

theorem payment : result (ctx start) pay = .applied one := by
  exact InvariantFallback.keep_original (e := pay.entry) (f := config (ctx start) pay)
    rfl (.inl rfl) (by decide) (by decide) rfl rfl
      ((InvariantDispatch.legal_iff (result := 0) (.inl rfl)).mp first_ok)

theorem numbers :
    middle sender = some (.account 78) ∧ middle receiver = some (.account 40) ∧
    last sender = some (.account 76) ∧ last receiver = some (.account 40) := by decide

theorem single_key (n : Int) : StateTable.domain (view middle [edit sender n]).ops [] = [sender] := by
  refine StateJournal.strict_ext StateTable.rank _ _ (StateTable.ascending _) ?_ ?_
  · decide
  · intro k
    simp [StateTable.mem_domain,view,edit,StateTable.touched]

theorem first_failure :
    let s := InvariantFold.scan (changes (ctx middle) retry.original)
    s.sum.toInt = -1 ∧ InvariantFold.sumOK s 2 = false ∧
    InvariantDispatch.check .full 0 (config (ctx middle) retry).tests = 147 := by
  simp only [config,retry,plan]
  delta InvariantView.inspect InvariantView.finalize InvariantView.records changes
  simp only [single_key]
  decide

theorem three :
    InvariantFallback.scopes retry.entry (config (ctx middle) retry) =
      [.full,.protocolOnly,.protocolOnly] ∧
    result (ctx middle) retry = .applied two ∧
    result (ctx middle) failed = .exclude (-181) := by
  simp only [result,config,two,failed,retry,plan,InvariantCommit.reset]
  delta InvariantView.inspect InvariantView.finalize InvariantView.records changes
  simp only [single_key]
  exact ⟨by decide,rfl,rfl⟩

theorem staged : selected (ctx start) pay = pay.original ∧
    selected (ctx middle) retry = retry.metadata.view := by
  refine ⟨?_,rfl⟩
  change (if false then pay.metadata.view else if InvariantDispatch.check .full 0
    (config (ctx start) pay).tests = 147 then pay.soft.view else pay.original) = _
  rw [first_ok]; rfl

theorem payment_ready : Ready (ctx start) pay.original 0 2 := by
  refine ⟨hit start [edit receiver 40,edit sender 78] (by decide),by decide,by rw [changes,first_keys]; decide,
    ?_,by unfold InvariantWords.fits; decide,by unfold InvariantWords.fits; decide,by decide⟩
  have list : changes (ctx start) pay.original =
      [⟨some (.account 100),.account 78,false⟩,⟨some (.account 20),.account 40,false⟩] := by rw [changes,first_keys]; rfl
  rw [list]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold Accounting.bounded
  decide

theorem retry_ready : Ready (ctx middle) retry.metadata.view 145 2 := by
  refine ⟨hit middle [edit sender 76] (by decide),by decide,by simp only [changes,retry,plan,single_key]; decide,
    ?_,by unfold InvariantWords.fits; decide,by unfold InvariantWords.fits; decide,by decide⟩
  have list : changes (ctx middle) retry.metadata.view =
      [⟨some (.account 78),.account 76,false⟩] := by simp only [changes,retry,plan,single_key]; rfl
  rw [list]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold Accounting.bounded
  decide

theorem first : Posted (ctx start) pay one := by
  refine ⟨Or.inl rfl,⟨by decide,by decide⟩,payment,?_⟩
  rw [staged.1]
  exact payment_ready

theorem second : Posted (ctx middle) retry two := by
  refine ⟨Or.inl rfl,⟨by decide,by decide⟩,three.2.1,?_⟩
  rw [staged.2]
  exact retry_ready

theorem avoided : (result (ctx middle) failed).burn false = 0 := by
  rw [three.2.2]; rfl

theorem chain :
    History start last (support (ctx start) pay one ++ support (ctx middle) retry two ++ []) 4 4 := by
  rw [List.append_assoc]
  have eq : target (ctx start) pay one = middle := by
    unfold target InvariantCommit.outgoing; rw [staged.1]; rfl
  have tail := (History.skip (x := ctx middle) (p := failed)
    (by rw [three.2.2]; rfl) (History.cons second (.nil last)))
  change History middle last _ _ _ at tail
  rw [← eq] at tail
  have h := History.cons first tail
  rw [eq,payment,three.2.1,avoided] at h
  exact h

def payer (amount : Int) : ResetSafety.Input :=
  ⟨1,none,none,true,true,some amount,none,0,.seq 1,
    ⟨false,false,false,false,false,⟨none,.empty,0,false⟩,false,false⟩⟩

def input (p : Plan) (cash : Int) (n : Nat) : InvariantRun.InputViews :=
  ⟨0,n,false,false,p.original,p.soft.view,p.metadata.view,p.firstLarge,p.secondLarge,false,payer cash⟩

theorem computed_payment : InvariantRun.build (ctx start) (input pay 100 2) = pay := by
  have pass : InvariantDispatch.check .full pay.entry.code (InvariantView.inspect (ctx start) pay.original 0 2) = 0 :=
    first_ok
  change Plan.mk pay.entry pay.original pay.soft
    (InvariantRun.attempt (payer 100) (InvariantFallback.firstPass pay.entry
      (InvariantView.inspect (ctx start) pay.original 0 2)
      (InvariantCommit.reset (ctx start) pay.soft 147)).fee pay.metadata.view)
      false false false = _
  unfold InvariantFallback.firstPass
  rw [pass]
  rfl

theorem computed_retry :
    InvariantRun.build (ctx middle) (input retry 78 1) = retry ∧
    InvariantRun.build (ctx middle) (input failed 78 1) = failed := by
  have pass : InvariantDispatch.check .full retry.entry.code
      (InvariantView.inspect (ctx middle) retry.original retry.entry.code retry.entry.fee) = 147 :=
    first_failure.2.2
  have aux : (InvariantFallback.firstPass retry.entry
      (InvariantView.inspect (ctx middle) retry.original retry.entry.code retry.entry.fee)
      (InvariantCommit.reset (ctx middle) retry.soft 147)).fee = 2 := by
    rw [InvariantFallback.firstPass,pass,if_pos rfl]
    rfl
  constructor
  · change Plan.mk retry.entry retry.original retry.soft
      (InvariantRun.attempt (payer 78) (InvariantFallback.firstPass retry.entry
        (InvariantView.inspect (ctx middle) retry.original retry.entry.code retry.entry.fee)
        (InvariantCommit.reset (ctx middle) retry.soft 147)).fee retry.metadata.view)
        true false false = _
    rw [aux]; rfl
  · change Plan.mk retry.entry retry.original retry.soft
      (InvariantRun.attempt (payer 78) (InvariantFallback.firstPass retry.entry
        (InvariantView.inspect (ctx middle) retry.original retry.entry.code retry.entry.fee)
        (InvariantCommit.reset (ctx middle) retry.soft 147)).fee retry.metadata.view)
        true true false = _
    rw [aux]; rfl

theorem outcomes :
    InvariantRun.execute (ctx start) (input pay 100 2) = .applied one ∧
    InvariantRun.execute (ctx middle) (input failed 78 1) = .exclude (-181) ∧
    InvariantRun.execute (ctx middle) (input retry 78 1) = .applied two := by
  unfold InvariantRun.execute
  rw [computed_payment,computed_retry.1,computed_retry.2]
  exact ⟨payment,three.2.2,three.2.1⟩

end XRPL.InvariantExample
