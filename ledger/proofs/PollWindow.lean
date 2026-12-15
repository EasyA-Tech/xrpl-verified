import Progress

/-! A virtual time zero, followed by actual polls numbered 1, 2, ...
    Growth is required only until the first phase transition. -/
namespace XRPL.PollWindow

structure Schedule (pending : Nat → Prop) (clock : Nat → Nat) (gap : Nat) : Prop where
  start : pending 0
  zero : clock 0 = 0
  positive : 0 < gap
  earlier : ∀ i, pending (i+1) → pending i
  progress : ∀ i, pending i → clock i < clock (i+1) ∧ clock (i+1) ≤ clock i + gap

/-- Index i counts previous calls. The committing call has index i+1. -/
def Last (pending : Nat → Prop) (i : Nat) := pending i ∧ ¬pending (i+1)

def limit (deadline minimum gap : Nat) := max (deadline + gap) (minimum * gap + 1)

def Forces (pending : Nat → Prop) (clock : Nat → Nat) (deadline minimum : Nat) : Prop :=
  ∀ i, pending i → minimum ≤ i+1 → deadline ≤ clock (i+1) → ¬pending (i+1)

variable {pending : Nat → Prop} {clock : Nat → Nat} {gap : Nat}

theorem from_polls (polls : Progress.Polls clock gap)
    (start : pending 0) (earlier : ∀ i, pending (i+1) → pending i) :
    Schedule pending clock gap :=
  ⟨start,polls.1,polls.2.1,earlier,fun i _ => polls.2.2 i⟩

theorem before (ok : Schedule pending clock gap) {i j : Nat}
    (le : i ≤ j) (live : pending j) : pending i := by
  induction j with
  | zero => exact (show i = 0 by omega).symm ▸ ok.start
  | succ j ih =>
    by_cases h : i = j+1
    · exact h.symm ▸ live
    exact ih (by omega) (ok.earlier _ live)

theorem unique (ok : Schedule pending clock gap) {i j : Nat}
    (a : Last pending i) (b : Last pending j) : i = j := by
  have left : ¬i+1 ≤ j := fun h => a.2 (before ok h b.1)
  have right : ¬j+1 ≤ i := fun h => b.2 (before ok h a.1)
  omega

theorem locate (ok : Schedule pending clock gap) {n : Nat} (closed : ¬pending n) :
    ∃ i, i+1 ≤ n ∧ Last pending i := by
  induction n with
  | zero => exact (closed ok.start).elim
  | succ n ih =>
    by_cases live : pending n
    · exact ⟨n,by omega,live,closed⟩
    obtain ⟨i,h,last⟩ := ih live
    exact ⟨i,by omega,last⟩

theorem at_start (ok : Schedule pending clock gap) (n : Nat) (live : pending n) :
    n ≤ clock n ∧ clock n ≤ n * gap := by
  induction n with
  | zero => simp [ok.zero]
  | succ n ih =>
    have prev := ok.earlier n live
    have ind := ih prev
    have step := ok.progress n prev
    rw [Nat.succ_mul]
    omega

theorem at_call (ok : Schedule pending clock gap) (i : Nat) (live : pending i) :
    i+1 ≤ clock (i+1) ∧ clock (i+1) ≤ (i+1)*gap := by
  have prior := at_start ok i live
  have step := ok.progress i live
  rw [Nat.succ_mul]
  omega

theorem by_index (ok : Schedule pending clock gap) {deadline minimum : Nat}
    (minPos : 0 < minimum) (trigger : Forces pending clock deadline minimum) :
    ¬pending (max deadline minimum) := by
  intro live
  let i := max deadline minimum - 1
  have eq : max deadline minimum = i + 1 := by unfold i; omega
  rw [eq] at live
  have prev := ok.earlier i live
  have lo := (at_call ok i prev).1
  exact trigger i prev (by omega) (by omega) live

theorem deadline_bound (ok : Schedule pending clock gap) {deadline minimum : Nat}
    (minPos : 0 < minimum) (trigger : Forces pending clock deadline minimum)
    {i : Nat} (last : Last pending i) :
    clock (i+1) < limit deadline minimum gap := by
  unfold limit
  by_cases count : i < minimum
  · have bound := (at_call ok i last.1).2
    have upper := Nat.mul_le_mul_right gap (show i+1 ≤ minimum from count)
    omega
  have prior : clock i < deadline := by
    cases i with
    | zero => omega
    | succ j =>
      have prev := ok.earlier j last.1
      have short : ¬deadline ≤ clock (j+1) :=
        fun after => trigger j prev (by omega) after last.1
      omega
  have step := (ok.progress i last.1).2
  omega

theorem completes (ok : Schedule pending clock gap) {deadline minimum : Nat}
    (minPos : 0 < minimum) (trigger : Forces pending clock deadline minimum) :
    ∃ i, Last pending i ∧ i+1 ≤ max deadline minimum ∧
      clock (i+1) < limit deadline minimum gap := by
  obtain ⟨i,le,last⟩ := locate ok (by_index ok minPos trigger)
  exact ⟨i,last,le,deadline_bound ok minPos trigger last⟩

end XRPL.PollWindow
