import FlowAccounting

/-! The offer counter is unsigned. Explicit load bounds separate
    mathematical increases from reduction modulo 2^32. -/
namespace XRPL.FlowBudget
open FlowRound
open FlowEngine (State Observe loop update overflow)
variable {c : Context} {n k : Nat} {s : State} {m : Observe} {cfg : Config}
  {ops : FlowCleanup.Query}

theorem limited (c : Context) (k : Nat) (bound : ∀ i ∈ c.active, (response c i).used ≤ k) :
    used c ≤ c.active.length * k := by
  have le : ∀ xs : List Nat, xs ⊆ c.active →
      ((xs.map (response c)).map Quote.used).sum ≤ xs.length * k := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro h
      have one := bound i (h List.mem_cons_self)
      have rest := ih (fun _ a => h (List.mem_cons_of_mem i a))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have segment := FlowPriority.attempted (c:=c)
  exact Nat.le_trans (le _ segment.subset) (Nat.mul_le_mul_right k segment.length_le)

theorem counted (nowrap : c.considered + used c < 2^32) :
    count c = c.considered + used c := Nat.mod_eq_of_lt nowrap

theorem exhausted (over : 1500 ≤ c.considered) : (result c).retried = false := by
  rw [Bool.eq_false_iff]
  exact fun h => Nat.not_lt_of_ge over (FlowPriority.requeue h).2.1

theorem after (over : 1500 ≤ count c) : stop c = false ↔ (result c).retried = true := by
  simp [stop,over]

theorem halt (over : 1500 ≤ c.considered) (nowrap : c.considered + used c < 2^32) :
    stop c = true := by
  have big : 1500 ≤ count c := by rw [counted nowrap]; omega
  simp [stop,exhausted over,big]

theorem low (go : stop c = false) (nowrap : c.considered + used c < 2^32) :
    c.considered < 1500 := by
  apply Classical.byContradiction
  intro bad
  have yes := halt (Nat.le_of_not_gt bad) nowrap
  exact Bool.false_ne_true (go.symm.trans yes)

theorem final_pass (heavy : 1500 ≤ s.considered)
    (nowrap : s.considered + used (FlowEngine.prepare cfg m s) < 2^32)
    (n : Nat) (ops : FlowCleanup.Query) :
    (loop cfg m ops n s).state.passes ≤ s.passes + 1 := by
  have yes := halt (c:=FlowEngine.prepare cfg m s) heavy nowrap
  cases n with
  | zero => rw [loop];exact Nat.le_add_right ..
  | succ n =>
    rw [loop]
    simp only [yes,if_true]
    (repeat' split) <;> simp [update]

theorem reranked (safe : 1500 + k + k ≤ 2^32)
    (bound : used (FlowEngine.prepare cfg m s) ≤ k)
    (again : (result (FlowEngine.prepare cfg m s)).retried = true)
    (spent : 1500 ≤ count (FlowEngine.prepare cfg m s))
    (next : used (FlowEngine.prepare cfg m (update ops s (FlowEngine.prepare cfg m s))) ≤ k)
    (n : Nat) :
    let z := update ops s (FlowEngine.prepare cfg m s)
    z.totals = s.totals ∧ z.saved = s.saved ∧
    (loop cfg m ops n z).state.passes ≤ s.passes + 2 := by
  let a := FlowEngine.prepare cfg m s
  have h := FlowPriority.requeue again
  have low' : a.considered < 1500 := h.2.1
  have small : a.considered + used a < 2^32 := by
    change used a ≤ k at bound
    omega
  have ne : FlowEngine.selected a = none := by simp [FlowEngine.selected,h.1,a]
  let z := update ops s a
  have room : z.considered + used (FlowEngine.prepare cfg m z) < 2^32 := by
    have eq : z.considered = a.considered + used a := counted small
    change used (FlowEngine.prepare cfg m z) ≤ k at next
    change used a ≤ k at bound
    omega
  refine ⟨?_,?_,final_pass (s:=z) spent room n ops⟩
  · change FlowEngine.total s (FlowEngine.selected a) = _
    rw [ne];rfl
  change (FlowEngine.selected a).toList ++ s.saved = _
  rw [ne];rfl

end XRPL.FlowBudget
