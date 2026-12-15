import FlowPriority
import FlowEngine

/-! Characterize the selected strand in the original, unsorted queue.
The relevant priority includes retry candidates as well as fills. -/
namespace XRPL.StrandSelectPriority
open FlowRound (Context judge result gate response price)
open StrandSelect (activate allows keep cost)

def live (c : Context) (i : Nat) : Bool := decide (judge c i ≠ .skip)
def first (c : Context) := c.active.find? (live c)

def Ranked (c : Context) (xs : List Nat) :=
  c.active = activate c.market.quality c.cfg.terms.limit xs

def Candidate (c : Context) (xs : List Nat) (i : Nat) :=
  i ∈ xs ∧ keep c.market.quality c.cfg.terms.limit i = true ∧ judge c i ≠ .skip

def Tie (c : Context) (xs : List Nat) (n : Nat) :=
  (xs.filter (fun k => c.market.quality k == some n)).find? (live c)

def Priority (c : Context) (xs : List Nat) (i : Nat) :=
  Candidate c xs i ∧ ∃ n, c.market.quality i = some n ∧ Tie c xs n = some i ∧
    ∀ j, Candidate c xs j → ∀ m, c.market.quality j = some m → n ≤ m

variable {c : Context} {xs : List Nat} {i j : Nat}

theorem first_iff : first c = some i ↔ judge c i ≠ .skip ∧
    ∃ pre tail, c.active = pre ++ i :: tail ∧ FlowPriority.skipped c pre := by
  simp [first,List.find?_eq_some_iff_append,live,FlowPriority.skipped]

theorem active_iff (rank : Ranked c xs) (many : 1 < xs.length) :
    i ∈ c.active ∧ judge c i ≠ .skip ↔ Candidate c xs i := by
  rw [rank,StrandSelect.mem many,Candidate,StrandSelect.keep_iff,and_assoc]

theorem priority (rank : Ranked c xs) (many : 1 < xs.length)
    (hit : first c = some i) : Priority c xs i := by
  obtain ⟨ok,pre,tail,queue,early⟩ := first_iff.mp hit
  have member : i ∈ c.active := by simp [queue]
  have candidate := (active_iff rank many).mp ⟨member,ok⟩
  obtain ⟨n,quality,_⟩ := StrandSelect.keep_iff.mp candidate.2.1
  have gate : allows c.cfg.terms.limit (some n) = true := by
    have h := candidate.2.1
    simpa [keep,quality] using h
  refine ⟨candidate,n,quality,?_,?_⟩
  · unfold Tie
    rw [← StrandSelect.stable_allowed (q := c.market.quality) _ gate,← rank,
      ← List.head?_filter,List.filter_filter,queue,List.filter_append]
    have skip : pre.filter (fun t => live c t && c.market.quality t == some n) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht
      simp [live,early t ht]
    rw [skip,List.nil_append,List.filter_cons_of_pos (by simp [live,quality,ok])]
    rfl
  · intro j h m word
    obtain ⟨mem,stop⟩ := (active_iff rank many).mpr h
    rw [queue,List.mem_append,List.mem_cons] at mem
    have later : j ∈ i :: tail := List.mem_cons.mpr (mem.resolve_left (fun a => stop (early _ a)))
    have sorted := StrandSelect.sorted (xs := xs) (q := c.market.quality) (l := c.cfg.terms.limit)
    rw [← rank,queue,List.pairwise_append,List.pairwise_cons] at sorted
    have le : cost c.market.quality i ≤ cost c.market.quality j := by
      rcases List.mem_cons.mp later with rfl | h'
      · exact Nat.le_refl _
      exact sorted.2.1.1 _ h'
    simpa [cost,quality,word] using le

theorem unique (a : Priority c xs i) (b : Priority c xs j) : i = j := by
  obtain ⟨ci,n,qi,hi,mini⟩ := a
  obtain ⟨cj,m,qj,hj,minj⟩ := b
  have eq := Nat.le_antisymm (mini j cj m qj) (minj i ci n qi)
  subst m
  exact Option.some.inj (hi.symm.trans hj)

theorem selection_iff (rank : Ranked c xs) (many : 1 < xs.length) :
    first c = some i ↔ Priority c xs i := by
  refine ⟨priority rank many,?_⟩
  intro p
  cases h : first c with
  | none =>
    obtain ⟨a,b⟩ := (active_iff rank many).mpr p.1
    have skip := List.find?_eq_none.mp h i a
    exact False.elim (skip (decide_eq_true b))
  | some k => rw [unique (priority rank many h) p]

theorem winner_iff (rank : Ranked c xs) (many : 1 < xs.length) :
    (result c).best = some i ↔ Priority c xs i ∧ gate c i = true ∧
      (response c i).success = true ∧ 0 < (response c i).amount.get ∧
      price c (response c i) = true := by
  rw [← selection_iff rank many,← FlowPriority.accepts,first_iff,result,FlowPriority.fill]
  constructor
  · rintro ⟨pre,tail,queue,early,accept⟩
    exact ⟨⟨by simp [accept],pre,tail,queue,early⟩,accept⟩
  rintro ⟨⟨_,pre,tail,queue,early⟩,accept⟩
  exact ⟨pre,tail,queue,early,accept⟩

theorem retry_iff (rank : Ranked c xs) (many : 1 < xs.length) :
    (result c).retried = true ↔ ∃ i, Priority c xs i ∧ judge c i = .rerank := by
  rw [result,FlowPriority.again]
  constructor
  · rintro ⟨pre,k,tail,queue,early,retry⟩
    exact ⟨k,priority rank many (first_iff.mpr ⟨by simp [retry],pre,tail,queue,early⟩),retry⟩
  rintro ⟨k,p,retry⟩
  obtain ⟨_,pre,tail,queue,early⟩ := first_iff.mp ((selection_iff rank many).mpr p)
  exact ⟨pre,k,tail,queue,early,retry⟩

theorem prepared (cfg : FlowRound.Config) (m : FlowEngine.Observe) (s : FlowEngine.State) :
    Ranked (FlowEngine.prepare cfg m s) s.next := rfl

theorem actual_winner {cfg : FlowRound.Config} {m : FlowEngine.Observe}
    {s : FlowEngine.State} {fill : FlowEngine.Fill}
    (many : 1 < s.next.length)
    (best : FlowEngine.selected (FlowEngine.prepare cfg m s) = some fill) :
    Priority (FlowEngine.prepare cfg m s) s.next fill.request.index := by
  unfold FlowEngine.selected at best
  cases hit : (result (FlowEngine.prepare cfg m s)).best with
  | none => simp [hit] at best
  | some k =>
    simp [hit] at best
    subst fill
    exact ((winner_iff (prepared cfg m s) many).mp hit).1

end XRPL.StrandSelectPriority
