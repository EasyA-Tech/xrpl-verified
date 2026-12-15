import PayDispatch

/-! Discharge execution and width assumptions from the selected two-row
    payment or the single-row reset, on any rule snapshot. -/
namespace XRPL.PayCertificate
open PayInput (Case Ready context)
open PayStage (trial images)
open PayDispatch (data request plan code retained stage outcome)
open InvariantCommit (Posted selected target operations support)
open ProtocolExecution (inputs)
open GuardRoute (Stage)
open SHAMap (Key)

def views (c : Case) (dry : Bool) := inputs (request c dry)
def final (c : Case) := target (context c) (plan c false) (retained c)
def keys (c : Case) := support (context c) (plan c false) (retained c)
def commands (c : Case) := operations (context c) (plan c false) (retained c)

variable {c : Case} {k : Key}

theorem chosen (h : Ready c) (dry : Bool) :
    ProtocolView.view (context c) (data c) (views c dry) = trial c (stage c) := by
  rw [views,ProtocolExecution.chosen]
  change trial c (GuardRoute.round (context c) (plan c dry)) = _
  rw [PayDispatch.round h]

theorem selection (h : Ready c) (dry : Bool) :
    selected (context c) (plan c dry) =
      GuardRoute.applyAt (ProtocolView.overlay (context c) (data c) (PayInput.payer c))
        (stage c) (trial c (stage c)) (GuardRoute.localResult 0 (stage c)) := by
  have same := GuardRoute.chosen (context c) (views c dry)
    (ProtocolView.overlay (context c) (data c) (PayInput.payer c))
  change selected (context c) (plan c dry) =
    GuardRoute.applyAt _ (GuardRoute.round (context c) (plan c dry))
    (ProtocolView.view (context c) (data c) (views c dry))
    (GuardRoute.localResult 0 (GuardRoute.round (context c) (plan c dry))) at same
  rw [PayDispatch.round h,chosen h] at same
  exact same

theorem posted (h : Ready c) : Posted (context c) (plan c false) (retained c) := by
  refine InvariantRun.certified (i := ProtocolView.run (context c) (data c) (views c false))
    (PayDispatch.applied h) ?_
  change InvariantView.Ready _ (selected (context c) (plan c false)) _ _
  rw [selection h]
  have base := PayBasic.ready (PayStage.priced h (stage c)) (PayStage.run h _) (PayStage.fresh c _) (code c)
  exact ⟨base.execution,base.fresh,base.size,base.fields,base.feeWidth,base.authWidth,base.policy⟩

theorem widths (h : Ready c) (dry : Bool) :
    ProtocolView.Width (context c) (data c) (views c dry) := by
  intro s
  have ok := PayBasic.width (PayStage.priced h s).toOrdinary h.width
    ((data c).base.prev.extra s)
  cases s <;> exact ⟨ok.sequence,ok.account,ok.escrow⟩

theorem compiled (h : Ready c) (dry : Bool) :
    InvariantRun.execute (context c)
      (ProtocolView.compiled (context c) (data c) (views c dry)) =
      InvariantFallback.finish dry (retained c) := by
  rw [ProtocolView.substitute (widths h dry)]
  exact PayDispatch.run h dry

theorem all (h : Ready c) :
    ProtocolExact.All (context c) (data c) (PayInput.payer c) (stage c)
      (trial c (stage c)) (code c) c.p.fee ∧
    ProtocolIff.Policy (context c) (data c) (PayInput.payer c) (stage c)
      (trial c (stage c)) (code c) c.p.fee := by
  have ok : Posted (context c) (ProtocolView.model (context c) (data c) (views c false))
    (retained c) := posted h
  have pass := ProtocolExact.selected_all ok
  have eq : GuardRoute.round (context c) (ProtocolView.model (context c) (data c) (views c false)) =
      stage c := PayDispatch.round h _
  rw [chosen h,eq] at pass
  exact ⟨pass,(ProtocolIff.policy (PayStage.priced h _).size).mp pass⟩

theorem commit (h : Ready c) (extra : List Key) (hd : Int) :
    let ks := StateTable.order (keys c ++ extra)
    Accounting.Commit (StateJournal.state c.base ks hd)
      (StateJournal.state (final c) ks (hd-c.p.fee)) c.p.fee c.p.fee :=
  InvariantCommit.committed (posted h) (fun _ m => List.mem_append_left _ m) hd

theorem once (h : Ready c) :
    (outcome c false).burn false = c.p.fee ∧
    StateTable.run c.base (commands c) =
      some {PayStage.table c (stage c) with destroyed := c.p.fee} ∧
    StateTable.burns (commands c) = c.p.fee := by
  obtain ⟨burn,go,count,_⟩ := InvariantCommit.single_charge (posted h)
  unfold InvariantCommit.outgoing at go
  rw [selection h] at go
  exact ⟨burn,go,count⟩

theorem table (h : Ready c) :
    final c = StateTable.result c.base (PayStage.table c (stage c)) := by
  unfold final target InvariantCommit.outgoing
  rw [selection h]; rfl

theorem success (h : Ready c) (pass : PayDispatch.blocked c = false) :
    final c c.src = some (.account (c.a.balance-c.p.fee-c.p.amount)) ∧
    final c c.dst = some (.account (c.b.balance+c.p.amount)) ∧
    ∀ j, j ≠ c.src → j ≠ c.dst → final c j = c.base j := by
  rw [table h,stage,if_neg (by simp [pass])]
  exact ⟨PayOps.pay_source h.distinct,PayOps.pay_destination,fun _ => PayOps.pay_frame⟩

theorem retry (h : Ready c) (bad : PayDispatch.blocked c = true) :
    final c c.src = some (.account (c.a.balance-c.p.fee)) ∧
    final c c.dst = some (.account c.b.balance) ∧ ∀ j, j ≠ c.src → final c j = c.base j := by
  rw [table h,stage,if_pos bad]
  exact ⟨by
      change StateTable.result c.base (PayOps.resetTable c.src c.a.balance c.p.fee) c.src = _
      rw [PayOps.reset_source,(PayInput.funded h).2],
    (PayOps.reset_frame h.distinct.symm).trans h.dest,fun _ => PayOps.reset_frame⟩

end XRPL.PayCertificate
