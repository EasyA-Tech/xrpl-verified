import PoolPostRows

namespace XRPL.PoolPostPayment
open PoolPostRows PoolFillReplay
open PoolSwapSequence (Reserves live total)
open PoolFillPublish (settle)

def postResult (market : Market) (rows : Rows) (terms : FlowFinish.Terms)
    (z : FlowEngine.Exit) : Option Rows := do
  let result := FlowEngine.output terms z
  if result.code ≠ 0 then none else
  let _ ← replay market (reserves rows) z.state.saved
  post market rows result.amount.pay result.amount.get

def commit (market : Market) (rows : Rows) (terms : FlowFinish.Terms)
    (z : FlowEngine.Exit) := (postResult market rows terms z).getD rows

variable {market : Market} {rows after : Rows} {terms : FlowFinish.Terms} {z : FlowEngine.Exit}

theorem rejected (bad : (FlowEngine.output terms z).code ≠ 0) :
    commit market rows terms z = rows := by simp [commit,postResult,bad]

theorem applied (pass : postResult market rows terms z = some after) :
    let a := FlowEngine.output terms z
    a.code = 0 ∧ Exact rows after a.amount.pay a.amount.get ∧
    ∃ v, settle market (reserves rows) terms z = some v := by
  unfold postResult at pass
  dsimp only at pass
  split at pass
  · contradiction
  next good =>
    have ok := Decidable.of_not_not good
    obtain ⟨v,replayed,paid⟩ := Option.bind_eq_some.mp pass
    exact ⟨ok,PoolPostRows.exact paid,v,by rw [settle,if_pos ok]; exact replayed⟩

theorem conserved (market : Market) (rows : Rows) (terms : FlowFinish.Terms) (z : FlowEngine.Exit) :
    Conserved rows (commit market rows terms z) := by
  unfold commit
  cases h : postResult market rows terms z with
  | none => exact ⟨rfl,rfl,rfl,rfl⟩
  | some v => exact PoolPostRows.conserved (applied h).2.1

theorem settled (cfg : FlowRound.Config) (m : FlowEngine.Observe)
    (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) (p : live (reserves rows)) :
    let run := FlowEngine.execute cfg m ops base slots
    let result := FlowFinish.publish base (FlowEngine.output cfg.terms run)
    postResult market rows cfg.terms run = some after →
    result.code = 0 ∧ Exact rows after result.amount.pay result.amount.get ∧
      settle market (reserves rows) cfg.terms run = some (reserves after) ∧
      live (reserves after) ∧ total (reserves rows) ≤ total (reserves after) ∧
      (0 < result.amount.pay → 0 < market.pool.fee → total (reserves rows) < total (reserves after)) ∧
      PoolFillTotals.Chain market (reserves rows) run.state.saved (reserves after) := by
  intro run result pass
  obtain ⟨ok,eq,v,hit⟩ := applied pass
  have code : result.code = 0 := by simp [result,FlowFinish.publish,ok]
  have e : Exact rows after result.amount.pay result.amount.get := by
    simp only [result,FlowFinish.publish,ok,if_true]
    exact eq
  obtain ⟨l,ge,_,good⟩ := PoolFillPublish.publish market cfg m ops base slots
    (reserves rows) v p hit
  obtain ⟨_,trace,a,b,_,gt⟩ := good code
  have same : v = reserves after := by
    have left : v.a = (reserves after).a := a.trans e.2.1.symm
    have right : v.b = (reserves after).b := Nat.add_right_cancel (b.trans e.2.2.1.symm)
    cases v
    simp only [reserves] at left right ⊢
    congr
  subst v
  exact ⟨code,e,hit,l,ge,gt,trace⟩

end XRPL.PoolPostPayment
