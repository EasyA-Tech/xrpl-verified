import OracleCounters

/-! Fold the actual operations, using the counter left by each previous step. -/
namespace XRPL.OracleHistory

open OracleLedger OracleCounters OracleExec OracleReserve OracleRow OracleCheck

def finish (s : World) (es : List Event) := es.foldl step s

def Safe (s : World) : List Event → Prop
  | [] => True
  | e::es => Fits (s.counts (slot e).1) (change s e) ∧
      -2 ≤ change s e ∧ change s e ≤ 2 ∧ Safe (step s e) es

def net (a : Nat) (s : World) : List Event → Int
  | [] => 0
  | e::es => (if a = (slot e).1 then change s e else 0) + net a (step s e) es

def contribution (s : World) (k : Slot) : List Event → Int
  | [] => 0
  | e::es => (if k = slot e then change s e else 0) + contribution (step s e) k es

variable {s : World} {p : Scope} {es : List Event} {k : Slot} {a : Nat}

theorem finish_cons {e : Event} : finish s (e::es) = finish (step s e) es := rfl

theorem history (ok : Coherent s) (es : List Event) : Coherent (finish s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons e es ih => exact ih (coherent ok e)

theorem fixed (away : ∀ e ∈ es, slot e ≠ k) :
    (finish s es).rows k = s.rows k ∧ (finish s es).pages k = s.pages k := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have first := frame (s := s) (away e (by simp)).symm
    have rest := ih (s := step s e) (fun x h => away x (List.mem_cons_of_mem _ h))
    exact ⟨rest.1.trans first.1, rest.2.trans first.2⟩

theorem by_document (ok : Coherent s) (es : List Event) (k : Slot) :
    units ((finish s es).rows k) = units (s.rows k) + contribution s k es := by
  induction es generalizing s with
  | nil => simp [finish, contribution]
  | cons e es ih =>
    rw [finish_cons, ih (coherent ok e), contribution]
    by_cases h : k = slot e
    · rw [if_pos h, h, balance ok]
      omega
    · rw [if_neg h, (frame h).1, Int.zero_add]

theorem single_limit (ok : Coherent s) (es : List Event) (k : Slot) :
    -2 ≤ contribution s k es ∧ contribution s k es ≤ 2 := by
  have := by_document ok es k
  have := units_bound ((finish s es).rows k)
  have := units_bound (s.rows k)
  omega

theorem closed_zero (ok : Coherent s) (before : s.rows k = none)
    (after : (finish s es).rows k = none) : contribution s k es = 0 := by
  have eq := by_document ok es k
  rw [before, after] at eq
  simpa [units] using eq.symm

theorem accounting (ok : Coherent s) (room : Room p s) (all : ∀ e ∈ es, Covered p e) :
    Room p (finish s es) ∧ Safe s es ∧ other p (finish s es) = other p s ∧
    ∀ a, (((finish s es).counts a).owner : Int) = (s.counts a).owner + net a s es := by
  induction es generalizing s with
  | nil => exact ⟨room, trivial, rfl, fun a => by simp [net, finish]⟩
  | cons e es ih =>
    have one := all e (by simp)
    obtain ⟨r,safe,inv,h⟩ := ih (coherent ok e) (room_step ok room one)
      (fun x hx => all x (List.mem_cons_of_mem _ hx))
    have b := adj_bound ok e
    refine ⟨r, ⟨fits ok room one, b.1, b.2, safe⟩, inv.trans (residual ok room one), ?_⟩
    intro a
    rw [finish_cons, h, net]
    by_cases ha : a = (slot e).1
    · rw [if_pos ha, ha, exact_move ok room one]
      omega
    · rw [if_neg ha, count_frame ha, Int.zero_add]

theorem ledger_total (ok : Coherent s) (room : Room p s) (all : ∀ e ∈ es, Covered p e) (a : Nat) :
    net a s es = total (finish s es) a (p.ids a) - total s a (p.ids a) := by
  obtain ⟨_,_,eq,h⟩ := accounting ok room all
  have diff := congrFun eq a
  unfold other at diff
  rw [h] at diff
  omega

end XRPL.OracleHistory
