import OfferEdit
import OfferCancelGate
import OfferDispatch
import OfferDomain
import DelegateProof

/-! An offer call can use the very same table and access state returned
    by a joint credential, domain and delegation history. -/
namespace XRPL.OfferCall
open OfferState
open OfferCancel (Key)

structure Context where
  r : Activation.Rules
  q : GateDispatch.Request
  v : CommonFlight.Validity
  view : DelegateJoint.State
  retain : Bool

structure Cancel where
  ctx : Context
  x : OfferCancel.Packet
  sequence : Option Nat
  owner : Bool

structure Create where
  ctx : Context
  x : OfferCreate.Packet
  ticket : Option Nat
  facts : OfferCreate.Facts
  app : OfferDecision.Facts
  edits : List OfferEdit.Edit

def sequence (e : Create) :=
  if e.ctx.q.sequence = 0 then e.ticket.getD 0 else e.ctx.q.sequence
def index (e : Create) := OfferBuild.key e.x (sequence e)
def replacement (e : Create) := e.x.cancel.map fun seq => (e.x.account,seq)
def target (c : Cancel) := OfferCancel.key c.x

noncomputable def cancelGate (c : Cancel) := OfferCancelGate.check
  (DelegateTree.grants c.ctx.view.tree) c.ctx.r c.ctx.q c.ctx.v c.x

noncomputable def permission (e : Create) := OfferDispatch.permission
  (DelegateTree.grants e.ctx.view.tree) e.ctx.r e.ctx.q e.ctx.v e.x
def claim (e : Create) := OfferCreate.claim e.ctx.r e.x
  (OfferDomain.facts e.ctx.r e.x e.facts e.ctx.view.data)
def review (e : Create) := OfferDomain.review e.ctx.r e.x e.facts e.ctx.view.data
def Admitted (e : Create) := permission e = 0 ∧ claim e = 0 ∧ review e = 0

def bits (s : State) (k : Key) :=
  match s.orders k with
  | none => []
  | some a => (OfferDetach.trial OfferPages.remove s.pages a.row).bits

def remove (s : State) (k : Key) :=
  OfferCancel.offerDelete ((s.orders k).map Order.row) (bits s k)

noncomputable def cancelCode (s : State) (c : Cancel) := (OfferCancelGate.evaluate
  (DelegateTree.grants c.ctx.view.tree) c.ctx.r c.ctx.q c.ctx.v c.x c.sequence
  c.owner ((s.orders (target c)).map Order.row) (bits s (target c))).code

def cancelFirst (s : State) (e : Create) : Int × State :=
  match replacement e with
  | none => (0,s)
  | some k => ((remove s k).code,OfferEdit.drop s k)

def decision (s : State) (e : Create) :=
  OfferDecision.apply e.ctx.r e.x e.app e.facts.close (cancelFirst s e).1

def crossing (s : State) (e : Create) :=
  if (OfferDecision.initial e.ctx.r e.x e.app).stopped then (cancelFirst s e).2
  else OfferEdit.run (cancelFirst s e).2 e.edits

def order (e : Create) := OfferBuild.build e.ctx.r e.x (sequence e) e.app

noncomputable def code (s : State) (e : Create) :=
  if permission e ≠ 0 then permission e else
  if claim e ≠ 0 then claim e else
  if review e ≠ 0 then review e else (decision s e).code

variable {s : State} {D : Scope} {k : Key} {c : Cancel} {e : Create}
  {id d : Nat} {xs : DelegateFlow.Batch} {H : DelegateJoint.Space}
  {stamp : DelegateJoint.Stamp} {us : List DelegateFlow.Use}

theorem removable (ok : Sound D s) (mem : D.keys k) :
    OfferCancel.Removable ((s.orders k).map Order.row) (bits s k) := by
  rw [← OfferCancel.delete_iff]
  cases h : s.orders k with
  | none => rfl
  | some a =>
    rw [bits,h]
    exact congrArg OfferCancel.Result.code (calls ok mem h).1

theorem cancel_iff (ok : Sound D s) (mem : D.keys (target c)) :
    cancelCode s c = 0 ↔ cancelGate c = 0 ∧
      (∃ n, c.sequence = some n ∧ c.x.offerSequence < n) ∧ c.owner = true := by
  rw [cancelCode,OfferCancelGate.all_iff,cancelGate,OfferCancelGate.check_iff]
  have h := removable ok mem
  simp only [h,and_true,true_and,and_assoc,and_left_comm,and_comm]

theorem first_ok (ok : Sound D s) (cover : ∀ k, replacement e = some k → D.keys k) :
    (cancelFirst s e).1 = 0 ∧ Sound D (cancelFirst s e).2 ∧
      OfferEdit.Shrinks (cancelFirst s e).2 s := by
  unfold cancelFirst
  split
  · exact ⟨rfl,ok,OfferEdit.refl _⟩
  · next h =>
    have mem := cover _ h
    exact ⟨OfferCancel.delete_iff.mpr (removable ok mem),OfferEdit.drop_ok ok mem,
      OfferEdit.dropped _ _⟩

theorem code_iff : code s e = 0 ↔ Admitted e ∧ (decision s e).code = 0 := by
  unfold code Admitted
  (repeat' split) <;> simp_all

theorem flight (pass : Admitted e) : OfferCreate.flight e.ctx.r e.x = 0 :=
  (OfferDispatch.run_iff.mp (OfferDispatch.permission_iff.mp pass.1).1).2.1

theorem belongs (pass : Admitted e) (dom : e.x.domain = some id) :
    CredAccess.access e.ctx.view.data e.facts.close id e.x.account = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,domain,_⟩ := OfferAdmission.claim_iff.mp pass.2.1
  exact (OfferDomain.ready dom (flight pass)).mp ⟨domain,pass.2.2⟩

theorem authorized (pass : Admitted e) (sent : e.ctx.q.tx.delegate = some d)
    (bd : DelegateJoint.Bounded H stamp xs)
    (h : DelegateJoint.replay stamp DelegateJoint.initial xs = some (e.ctx.view,us))
    (inScope : H.delegates (e.x.account,d)) :
    DelegateRights.Authorization (DelegateFlow.changes xs) (e.x.account,d) 8 := by
  obtain ⟨_,_,row,hit,held⟩ := OfferDispatch.delegated sent pass.1
  apply (DelegateProof.final_grant bd h inScope 8).mp
  change DelegateTree.read e.ctx.view.tree (e.x.account,d) = some row at hit
  rw [hit]
  exact held

theorem qualified (pass : Admitted e) (dom : e.x.domain = some id)
    (bd : DelegateJoint.Bounded H stamp xs)
    (h : DelegateJoint.replay stamp DelegateJoint.initial xs = some (e.ctx.view,us))
    (now : e.facts.close < 2^32) :
    DelegateAccess.Qualified xs e.ctx.view.data e.facts.close id e.x.account :=
  (DelegateAccess.access_iff (CredBuild.ready (DelegateProof.inputs bd))
    (DelegateProof.result bd h).2.1 now).mp (belongs pass dom)


end XRPL.OfferCall
