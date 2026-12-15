import PoolFillReplay

namespace XRPL.PoolFillTotals
open FlowEngine (Fill State)
open PoolFillReplay
open PoolSwapSequence (Reserves live total)

def sum : List Fill → BookStep.Amounts
  | [] => ⟨0,0⟩
  | f :: fs => StepTotal.plus (sum fs) f.quote.amount

def Matches (s : State) := sum s.saved = s.totals

theorem update (ops : FlowCleanup.Query) (c : FlowRound.Context)
    {s : State} (h : Matches s) : Matches (FlowEngine.update ops s c) := by
  unfold Matches at *
  cases z : FlowEngine.selected c <;> simp [FlowEngine.update,z,FlowEngine.total,sum,h]

theorem loop (cfg : FlowRound.Config) (m : FlowEngine.Observe) (ops : FlowCleanup.Query)
    (n : Nat) {s : State} (h : Matches s) : Matches (FlowEngine.loop cfg m ops n s).state := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [FlowEngine.loop]
    split
    · dsimp only
      split
      · exact h
      · split
        · exact update ops _ h
        · exact ih (update ops _ h)
    · exact h

theorem execute (cfg : FlowRound.Config) (m : FlowEngine.Observe) (ops : FlowCleanup.Query)
    (base : Nat) (slots : List Nat) :
    Matches (FlowEngine.execute cfg m ops base slots).state :=
  loop cfg m ops 999 (s := FlowEngine.initial base slots) rfl

def Chain (m : Market) (r : Reserves) : List Fill → Reserves → Prop
  | [], v => v = r
  | f::fs, v => ∃ u, Chain m r fs u ∧ Accepted m fs.length u v f

theorem accounting {m : Market} {r v : Reserves} {fs : List Fill}
    (p : live r) (ok : replay m r fs = some v) :
    fs.length ≤ 30 ∧ live v ∧ v.a = r.a + (sum fs).pay ∧ v.b + (sum fs).get = r.b ∧
    total r ≤ total v ∧ (fs ≠ [] → 0 < m.pool.fee → total r < total v) ∧ Chain m r fs v := by
  induction fs generalizing v with
  | nil =>
    cases ok
    exact ⟨by decide,p,rfl,rfl,Nat.le_refl _,fun h => False.elim (h rfl),rfl⟩
  | cons f fs ih =>
    rw [replay] at ok
    obtain ⟨u,prior,hit⟩ := Option.bind_eq_some.mp ok
    obtain ⟨_,l,a,b,g,_,chain⟩ := ih prior
    obtain ⟨n,live',x,y,d,t,accepted⟩ := sound l hit
    refine ⟨n,live',?_,?_,Nat.le_trans g d,fun _ fee => Nat.lt_of_le_of_lt g (t fee),
      u,chain,accepted⟩
    · simp only [sum,StepTotal.plus]; omega
    · simp only [sum,StepTotal.plus]; omega

end XRPL.PoolFillTotals
