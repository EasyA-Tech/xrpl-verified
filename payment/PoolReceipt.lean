import FlowSums
import PoolRVLedger
import PoolRVCalls

namespace XRPL.PoolReceipt
open PoolPostRows PoolPostWords PoolPostSeries
open PoolSwapSequence (total live)
open FlowAccounting (tally)
open FlowEngine (Fill)

theorem member {xs : List Fill} {f : Fill} (mem : f ∈ xs) :
    f.quote.amount.pay ≤ (tally xs).pay ∧ f.quote.amount.get ≤ (tally xs).get := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have h : tally (a::xs) = StepTotal.plus a.quote.amount (tally xs) := by
      simp [tally,StepTotal.plus]
    rw [h]
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    · have q := ih m
      simp only [StepTotal.plus]; omega

theorem sorted {xs : List Fill} (h : StepTotal.valid (tally xs)) :
    FlowSums.checked xs = some (tally xs) := by
  have ok : FlowSums.Small xs := by
    intro f mem
    have ⟨a,b⟩ := member mem
    exact ⟨Nat.lt_of_le_of_lt a h.1,Nat.lt_of_le_of_lt b h.2⟩
  rw [FlowSums.fold ok,if_neg (by unfold StepTotal.valid StepTotal.fits at h; omega)]

variable {p : Payment} {r v : Rows}

theorem accepted (bounded : Bounded r) (l : live (reserves r)) (posted : attempt p r = some v) :
    let s := (run p).state
    let a := tally s.saved
    result p = ⟨0,a,s.ledger.view,[]⟩ ∧
    FlowSums.checked s.saved = some a ∧
    s.saved.length ≤ 30 ∧ s.passes ≤ 999 ∧
    s.saved.Pairwise (fun f g => f.request.serial > g.request.serial) ∧
    (∀ f ∈ s.saved, FlowAccounting.entered p.cfg p.observe p.slots f) ∧
    PoolFillTotals.Chain p.market (reserves r) s.saved (reserves v) ∧
    Exact r v a.pay a.get ∧ Conserved r v ∧ Bounded v ∧
    PoolRVLedger.Verified r v a.pay a.get ∧
    total (reserves r) ≤ total (reserves v) ∧
    (0 < a.pay → 0 < p.market.pool.fee → total (reserves r) < total (reserves v)) := by
  intro s a
  have h : (FlowEngine.run p.cfg p.observe p.ops p.base p.slots).code = 0 :=
    (PoolPostPayment.applied posted).1
  have book : FlowAccounting.Ledger p.cfg p.observe p.slots s :=
    FlowAccounting.accounts p.cfg p.observe p.ops p.base p.slots
  have publish : result p = ⟨0,a,s.ledger.view,[]⟩ := by
    have u : result p = ⟨0,s.totals,s.ledger.view,[]⟩ := FlowOutcome.published h
    rw [u,book.totals]
  have fits : StepTotal.valid a := by
    have k : StepTotal.valid s.totals := (FlowOutcome.ok.mp h).2.1
    rw [book.totals] at k
    exact k
  obtain ⟨_,eq,replay,_,ge,gt,chain⟩ :=
    PoolPostPayment.settled p.cfg p.observe p.ops p.base p.slots
      (market := p.market) l posted
  have n := (PoolFillPublish.publish p.market p.cfg p.observe p.ops p.base
    p.slots (reserves r) (reserves v) l replay).2.2.2
  have code : (result p).code = 0 := by rw [publish]
  have len := (n code).1
  change Exact r v (result p).amount.pay (result p).amount.get at eq
  change 0 < (result p).amount.pay → _ at gt
  rw [publish] at eq gt
  have same := PoolPostRows.conserved eq
  exact ⟨publish,sorted fits,len,(FlowOutcome.bounded ..).1,book.order,book.fills,chain,
    eq,same,preserve bounded same,PoolRVLedger.payment bounded eq,ge,gt⟩

end XRPL.PoolReceipt
