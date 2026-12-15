import ProposalProof
import ProposalPayment

/-! Synthetic ProposalPayment example continued into the reservation history. -/
namespace XRPL.ProposalExample
open ProposalBook ProposalHelpers ProposalTrace ProposalPayment ProposalBalance ProposalPolicy

def cfg : Config := ⟨rules,fun _ => 123⟩
def base : State := ⟨ledger.tickets,ledger.proposals⟩
def cause : Launch := ⟨packet,submitted,.valid,some inner,ledger,⟨true,0,some 4,none⟩⟩
def start : Event := ⟨.create cause,true⟩
def atKey : Ticket := (42,9)
def row := ProposalApply.newRow packet cause.facts 4
def openBook : State := ⟨base.tickets,fun k => if k = atKey then some row else none⟩
def facts : DeleteFacts := ⟨true,true,true,true⟩
def cancelAt (who close : Nat) : Event := ⟨.cancel ⟨atKey,who,close,100,facts⟩,true⟩
def signed : Tx :=
  {packet.tx with pubKey := some (0xed :: List.replicate 32 8), txnSignature := some (List.replicate 64 7)}
def changed : Tx :=
  {signed with payload := [(393217,NativeWire.amount 1000001),(393224,NativeWire.amount payment.fee),
      (524291,NativeWire.account (some payment.dst))]}
def take (tx : Tx) (f := facts) : Event := ⟨.consume (.ordinary tx 15) true f,true⟩
def broken := take signed {facts with removed := false}
def prior : List Event := [start,start,cancelAt 87 1009,take changed,broken]
def path := prior ++ [take signed,take signed]
def cancelled := prior ++ [cancelAt 87 1010,take changed]

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem valid : Sound base := by simp [Sound,base,ledger]

theorem issued : decision cfg base start = some ⟨some row,false,5⟩ := by
  apply decision_iff.mpr
  refine ⟨by decide,rfl,created.mpr ⟨rfl,?_,rfl,rfl,4,rfl,rfl⟩⟩
  exact submitted_pass

theorem opened : step cfg base start = openBook := by
  rw [step,issued]
  simp [put,openBook,start,slot,Action.slot,atKey,ProposalCreate.key,packet,payment,base,ledger,cause]

theorem duplicate_attempt : admitCode cfg openBook cause = 149 ∧
    decision cfg openBook start = none := by
  have g : admitCode cfg openBook cause = 149 := submitted_duplicate row
  exact ⟨g,by
    change (if on cfg && true then attempt cfg openBook (.create cause) else none) = none
    rw [if_pos (by decide)]
    simp [attempt,launch,g,select]⟩

theorem pending :
    decision cfg openBook (cancelAt 87 1009) = none ∧
    decision cfg openBook (take changed) = none ∧
    decision cfg openBook broken = none ∧
    decision cfg openBook (cancelAt 42 1009) = some ⟨none,false,-5⟩ ∧
    decision cfg openBook (cancelAt 87 1010) = some ⟨none,false,-5⟩ ∧
    decision cfg openBook (take signed) = some ⟨none,true,-5⟩ := by decide

theorem before : run cfg base prior = openBook := by
  have g := pending
  change step cfg (step cfg (step cfg (step cfg (step cfg base start) start)
    (cancelAt 87 1009)) (take changed)) broken = openBook
  rw [opened]
  have unchanged {e : Event} (h : decision cfg openBook e = none) :
      step cfg openBook e = openBook := by rw [step,h]
  rw [unchanged duplicate_attempt.2,unchanged g.1,unchanged g.2.1,unchanged g.2.2.1]

theorem restricted : (run cfg base path).rows atKey = none ∧
    (run cfg base path).tickets atKey = false ∧
    decision cfg (run cfg base path) (take signed) = none := by
  simp only [path,run,List.foldl_append]
  rw [show List.foldl (step cfg) base prior = openBook from before]
  decide

theorem expiry : (run cfg base cancelled).tickets atKey = false ∧
    (run cfg base cancelled).rows atKey = none ∧
    (step cfg openBook (cancelAt 87 1010)).tickets atKey = true ∧
    decision cfg (step cfg openBook (cancelAt 87 1010)) (take changed) = some ⟨none,true,0⟩ := by
  simp only [cancelled,run,List.foldl_append]
  rw [show List.foldl (step cfg) base prior = openBook from before]
  decide

theorem single_use : spent cfg base path = [atKey] ∧ journal (payer 42) cfg base path = 0 := by
  have available' : atKey ∈ spent cfg base path := by
    apply Classical.byContradiction
    intro h
    have alive := (available cfg base path atKey).mpr ⟨by decide,h⟩
    rw [restricted.2.1] at alive
    contradiction
  have only : ∀ k ∈ spent cfg base path, k = atKey := by
    intro k m
    exact beq_iff_eq.mp (initially_available valid m : (k == atKey) = true)
  have nd := unique valid cfg path
  have count := balance (payer 42) cfg base (ks := [atKey]) (by simp)
    (es := path) (by simp [path,prior,slot,start,Action.slot,cancelAt,take,broken,Use.slot]
                      <;> decide)
  constructor
  · cases eq : spent cfg base path with
    | nil => simp [eq] at available'
    | cons a xs =>
      rw [eq] at nd only
      have ak := only a List.mem_cons_self
      cases xs with
      | nil => simp [ak]
      | cons b xs =>
        have bk := only b (by simp)
        simp [ak,bk] at nd
  · simpa [total, restricted.1,units, show base.rows atKey = none from rfl] using count.symm

def afterStart := [start,cancelAt 87 1009,take changed,broken,take signed,take signed]

theorem no_release : NoRelease cfg openBook atKey afterStart := by
  have noop {e : Event} (h : decision cfg openBook e = none) :
      step cfg openBook e = openBook := by rw [step,h]
  have h := pending
  simp only [afterStart,NoRelease,noop duplicate_attempt.2,noop h.1,noop h.2.1,noop h.2.2.1]
  simp [start,cancelAt,take,broken,duplicate_attempt.2,h.1]
  exact fun _ => h.1

theorem matching : matched cfg openBook atKey row afterStart := by
  have hit : atKey ∈ spent cfg openBook afterStart := by
    have eq := single_use.1
    change spent cfg base (start::afterStart) = _ at eq
    rw [spent,issued,opened] at eq
    have all : spent cfg openBook afterStart = [atKey] := eq
    simp [all]
  have baseRow : openBook.rows atKey = some row := by simp [openBook]
  exact (paired baseRow no_release).elim (fun h => (h.2 hit).elim) And.left

end XRPL.ProposalExample
