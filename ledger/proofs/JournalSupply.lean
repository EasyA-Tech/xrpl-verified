import JournalLinks
import MPTConservation

/-! Joint XRP fee and public-token supply statements for one application. -/
namespace XRPL.JournalSupply
open JournalChecks
open InvariantView (Context Attempt)
open InvariantRun (InputViews)
open InvariantFallback (Candidate)
open InvariantCommit (Posted target)
open MPTConservation (State combined Frame Addressed Valid Erased Conserves gap)
open InvariantMPTBalance (Required items)
open SHAMap (Key)

theorem same_preimage (id : MPTIndex.Issue) :
    MPTIndex.issueInput id = MPTConservation.preimage id := by
  rw [MPTIndex.issueInput,MPTConservation.preimage,RootCodec.word_bytes]
  rfl

theorem same_index (h : SHAMap.Hash) (id : MPTIndex.Issue) (a : FreezeLines.ID) :
    MPTIndex.index h id a = h (MPTIndex.holderInput (h (MPTConservation.preimage id)) a) := by
  rw [MPTIndex.index,same_preimage]

def ledger (x : Context) (d : Data) (i : InputViews) :=
  balances x (view x d i) (obs x d i)

structure Inputs (x : Context) (d : Data) (i : InputViews) (f : State) : Prop where
  erased : Erased (ledger x d i)
  addressed : Addressed (obs x d i).proposals.hash (ledger x d i)
  frame : Frame f (ledger x d i)
  valid : Valid (combined f (ledger x d i) false)

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate} {f : State}

theorem preserved (h : Posted x (model x d i) a) (must : Required x.rules x.tx a.code)
    (ex : Inputs x d i f) :
    let rs := ledger x d i
    Valid (combined f rs true) ∧ MPTArithmetic.Defined (items rs) ∧
    MPTArithmetic.finite x.rules x.tx a.code rs = some true ∧
    Conserves a.code (combined f rs false) (combined f rs true) :=
  MPTConservation.table_verified (x := x) (attempt := view x d i)
    (extra := TokenProjection.balance ∘ (obs x d i).tokens)
    must ex.erased ex.addressed ex.frame ex.valid (accepted h).balances

theorem balanced (h : Posted x (model x d i) a) (must : Required x.rules x.tx a.code)
    (ex : Inputs x d i f) (id : MPTIndex.Issue)
    (exactStart : (combined f (ledger x d i) false).outstanding id =
      (combined f (ledger x d i) false).holders id) :
    (combined f (ledger x d i) true).outstanding id =
      (combined f (ledger x d i) true).holders id := by
  have eq := (preserved h must ex).2.2.2.1 id
  rw [gap,gap,exactStart] at eq
  omega

theorem joint (width : GuardMachine.AllWidths x d.prev (installed x d i))
    (inputs : GuardBounds.Inputs x d.prev (installed x d i))
    (go : InvariantRun.execute x (compiled x d i) = .applied a)
    (must : Required x.rules x.tx a.code) (ex : Inputs x d i f) (keys : List Key) (hd : Int) :
    let p := model x d i
    let rs := ledger x d i
    let ks := StateTable.order (InvariantCommit.support x p a ++ keys)
    Valid (combined f rs true) ∧ Conserves a.code (combined f rs false) (combined f rs true) ∧
    ResetSafety.Priced i.payer x.authorized a.code a.fee ∧
    StateTable.burns (InvariantCommit.operations x p a) = a.fee ∧
    Accounting.Commit (StateJournal.state x.base ks hd)
      (StateJournal.state (target x p a) ks (hd-a.fee)) a.fee x.authorized := by
  obtain ⟨ok,_,_,same⟩ := preserved (posted width inputs go) must ex
  rw [substitute width] at go
  exact ⟨ok,same,(committed go inputs keys hd).2.2.2⟩

end XRPL.JournalSupply
