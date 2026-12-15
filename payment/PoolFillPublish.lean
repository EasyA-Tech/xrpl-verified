import PoolFillTotals

namespace XRPL.PoolFillPublish
open FlowEngine (Fill State Exit)
open PoolFillReplay PoolFillTotals
open PoolSwapSequence (Reserves live total)

theorem success (t : FlowFinish.Terms) (z : Exit)
    (ok : (FlowEngine.output t z).code = 0) :
    (FlowEngine.output t z).amount = z.state.totals := by
  rw [FlowEngine.output] at ok ⊢
  cases h : z.reason with
  | dry => simp [h,FlowFinish.failure] at ok
  | timeout => simp [h,FlowFinish.failure] at ok
  | finished =>
    simp only [h] at ok
    dsimp only
    rw [FlowFinish.amount (FlowFinish.ok.mp ok)]
    rfl

def settle (m : Market) (r : Reserves) (terms : FlowFinish.Terms) (z : Exit) :=
  if (FlowEngine.output terms z).code = 0 then replay m r z.state.saved else some r

theorem rejected {terms : FlowFinish.Terms} {z : Exit} (m : Market) (r : Reserves)
    (no : (FlowEngine.output terms z).code ≠ 0) :
    settle m r terms z = some r := by rw [settle,if_neg no]

theorem publish (market : Market) (cfg : FlowRound.Config) (m : FlowEngine.Observe)
    (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) (r v : Reserves) (p : live r) :
    let z := FlowEngine.execute cfg m ops base slots
    let result := FlowFinish.publish base (FlowEngine.output cfg.terms z)
    settle market r cfg.terms z = some v →
    live v ∧ total r ≤ total v ∧
      (result.code ≠ 0 → v = r ∧ result.view = base) ∧
      (result.code = 0 → z.state.saved.length ≤ 30 ∧ Chain market r z.state.saved v ∧
        v.a = r.a + result.amount.pay ∧ v.b + result.amount.get = r.b ∧
        result.amount.get < r.b ∧
        (0 < result.amount.pay → 0 < market.pool.fee → total r < total v)) := by
  intro z result hit
  by_cases ok : (FlowEngine.output cfg.terms z).code = 0
  · rw [settle,if_pos ok] at hit
    obtain ⟨n,q,a,b,g,t,c⟩ := accounting p hit
    have eq : sum z.state.saved = result.amount := by
      simp only [result,FlowFinish.publish,ok,if_true]
      rw [success cfg.terms z ok]
      exact execute cfg m ops base slots
    rw [eq] at a b
    have nz : result.code = 0 := by simp [result,FlowFinish.publish,ok]
    refine ⟨q,g,fun h => False.elim (h nz),fun _ => ⟨n,c,a,b,?_,?_⟩⟩
    · have := q.2; omega
    · intro paid
      apply t
      intro empty
      rw [empty] at eq
      rw [←eq] at paid
      exact Nat.lt_irrefl 0 paid
  · rw [rejected market r ok] at hit
    cases hit
    exact ⟨p,Nat.le_refl _,fun _ => ⟨rfl,by simp [result,FlowFinish.publish,ok]⟩,
      fun h => by simp [result,FlowFinish.publish,ok] at h⟩

end XRPL.PoolFillPublish
