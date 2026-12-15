import CloseVotes

/-! Disputed transaction update and stall tests for the default avalanche
    parameters. Counts are observed after any stale peer votes were removed. -/
namespace XRPL.RoundStall
open CloseVotes

structure Dispute where
  yays : Nat
  nays : Nat
  ours : Bool
  stage : Stage := .init
  rounds : Nat := 0
  unchanged : Nat := 0
  deriving Repr, DecidableEq

def support (d : Dispute) (proposing : Bool) : Nat :=
  d.yays + (proposing && d.ours).toNat

def total (d : Dispute) (proposing : Bool) : Nat :=
  d.nays + d.yays + proposing.toNat

def percent (d : Dispute) (proposing : Bool) :=
  support d proposing * 100 / total d proposing

def passive (d : Dispute) :=
  (d.ours && d.nays == 0) || (!d.ours && d.yays == 0)

def stageAfter (d : Dispute) (pct : Nat) := advance d.stage pct (d.rounds + 1) 2

def position (d : Dispute) (proposing : Bool) (s : Stage) : Bool :=
  if proposing then decide (percent d true > weight s) else decide (d.yays > d.nays)

def update (d : Dispute) (proposing : Bool) (pct : Nat) : Dispute :=
  if passive d then d else
    let s := stageAfter d pct
    let newVote := position d proposing s
    {d with stage := s, rounds := if s = d.stage then d.rounds + 1 else 0
            ours := newVote, unchanged := if newVote = d.ours then d.unchanged + 1 else 0}

theorem unchanged_if_unopposed (d : Dispute) (proposing : Bool) (pct : Nat)
    (unopposed : (d.ours = true ∧ d.nays = 0) ∨ (d.ours = false ∧ d.yays = 0)) :
    update d proposing pct = d := by
  have h : passive d = true := by simpa [passive] using unopposed
  simp [update,h]

theorem updated_vote (d : Dispute) (proposing : Bool) (pct : Nat)
    (active : passive d = false) : (update d proposing pct).ours = true ↔
    (if proposing then
      (weight (stageAfter d pct) + 1) * total d true ≤ support d true * 100
     else d.nays < d.yays) := by
  have pos : 0 < total d true := by simp [total]
  cases proposing <;> simp [update,active,position,percent,gt_iff_lt]
  exact Nat.le_div_iff_mul_le pos

theorem reset_iff (d : Dispute) (proposing : Bool) (pct : Nat)
    (active : passive d = false) :
    ((update d proposing pct).rounds = 0 ↔ (update d proposing pct).stage ≠ d.stage) ∧
    ((update d proposing pct).unchanged = 0 ↔ (update d proposing pct).ours ≠ d.ours) := by
  simp [update,active]

def stalled (d : Dispute) (proposing : Bool) (quiet : Nat) : Bool :=
  if cutoff (nextStage d.stage) > cutoff d.stage ∨ d.rounds < 2 then false
  else if proposing ∧ d.unchanged < 2 then false
  else if quiet < 4 ∧ (proposing ∧ d.unchanged < 4) then false
  else if total d proposing = 0 then false
  else decide (percent d proposing > 80 ∨ percent d proposing < 20)

def Extreme (d : Dispute) (proposing : Bool) : Prop :=
  81 * total d proposing ≤ 100 * support d proposing ∨
  100 * support d proposing < 20 * total d proposing

def Stuck (d : Dispute) (proposing : Bool) (quiet : Nat) : Prop :=
  d.stage = .stuck ∧ 2 ≤ d.rounds ∧
  (proposing = true → 2 ≤ d.unchanged ∧ (4 ≤ quiet ∨ 4 ≤ d.unchanged)) ∧
  0 < total d proposing ∧ Extreme d proposing

theorem extreme_iff (d : Dispute) (proposing : Bool) (n : 0 < total d proposing) :
    (percent d proposing > 80 ∨ percent d proposing < 20) ↔ Extreme d proposing := by
  change (81 ≤ _ / total d proposing ∨ _ / total d proposing < 20) ↔ _
  rw [Nat.le_div_iff_mul_le n,Nat.div_lt_iff_lt_mul n]
  unfold Extreme
  omega

theorem stalled_iff (d : Dispute) (proposing : Bool) (quiet : Nat) :
    stalled d proposing quiet = true ↔ Stuck d proposing quiet := by
  have state : cutoff (nextStage d.stage) > cutoff d.stage ↔ d.stage ≠ .stuck := by
    cases d.stage <;> decide
  by_cases n : total d proposing = 0
  · simp [stalled,n,Stuck]
  have pos : 0 < total d proposing := by omega
  cases proposing <;> simp [stalled,state,Stuck,n,pos,extreme_iff d _ pos,and_assoc]

theorem observer (d : Dispute) (quiet : Nat) :
    stalled d false quiet = true ↔ d.stage = .stuck ∧ 2 ≤ d.rounds ∧
    0 < d.nays + d.yays ∧ (81*(d.nays+d.yays) ≤ 100*d.yays ∨
      100*d.yays < 20*(d.nays + d.yays)) := by
  simp [stalled_iff,Stuck,Extreme,support,total]

def blocked (agreed proposing : Bool) (quiet : Nat) (ds : List Dispute) :=
  agreed && !ds.isEmpty && ds.all (fun d => stalled d proposing quiet)

theorem blocked_iff (agreed proposing : Bool) (quiet : Nat) (ds : List Dispute) :
    blocked agreed proposing quiet ds = true ↔
    agreed = true ∧ ds ≠ [] ∧ ∀ d ∈ ds, Stuck d proposing quiet := by
  simp [blocked,stalled_iff,and_assoc]

/-- Two active high-time evaluations per nonfinal stage suffice to move
    through the table. At stuck, two active evaluations build the counter. -/
def remaining (s : Stage) : Nat :=
  match s with
  | .init => 8 | .mid => 6 | .late => 4 | .stuck => 2

def wait (d : Dispute) : Nat := remaining d.stage - min d.rounds 2

theorem decreases (d : Dispute) (proposing : Bool) (pct : Nat)
    (active : passive d = false) (high : 200 ≤ pct)
    (ok : d.stage ≠ .stuck → d.rounds < 2) :
    wait (update d proposing pct) = wait d - 1 := by
  by_cases one : 2 ≤ d.rounds + 1
  · have adv : stageAfter d pct = nextStage d.stage := high_stage _ high one
    cases s : d.stage <;>
      simp [wait,update,active,adv,s,nextStage,remaining] at * <;> omega
  have stay : stageAfter d pct = d.stage := by simp [stageAfter,advance,one]
  cases s : d.stage <;>
    simp [wait,update,active,stay,s,remaining] <;> omega

theorem update_invariant (d : Dispute) (proposing : Bool) (pct : Nat)
    (active : passive d = false) (high : 200 ≤ pct) :
    (update d proposing pct).stage ≠ .stuck → (update d proposing pct).rounds < 2 := by
  by_cases one : 2 ≤ d.rounds + 1
  · have adv : stageAfter d pct = nextStage d.stage := high_stage _ high one
    cases s : d.stage <;> simp [update,active,adv,s,nextStage]
  simp only [update,active,Bool.false_eq_true,if_false]
  intro _
  split <;> omega

theorem wait_zero (d : Dispute) : wait d = 0 ↔ d.stage = .stuck ∧ 2 ≤ d.rounds := by
  cases h : d.stage <;> simp [wait,remaining,h] <;> omega

/-- High progress and an opposing peer at each evaluation are explicit.
    The early-return paths leave the stage counters unchanged. -/
theorem after_eight (ds : Nat → Dispute) (pct : Nat → Nat) (proposing : Nat → Bool)
    (init : (ds 0).stage ≠ .stuck → (ds 0).rounds < 2)
    (step : ∀ i < 8, ds (i+1) = update (ds i) (proposing i) (pct i))
    (high : ∀ i < 8, 200 ≤ pct i) (active : ∀ i < 8, passive (ds i) = false) :
    (ds 8).stage = .stuck ∧ 2 ≤ (ds 8).rounds := by
  have inv : ∀ n ≤ 8, ((ds n).stage ≠ .stuck → (ds n).rounds < 2) ∧
      wait (ds n) ≤ 8 - n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨init,?_⟩
      cases s : (ds 0).stage <;> simp [wait,remaining,s] <;> omega
    | succ n ih =>
      intro hn
      obtain ⟨a,b⟩ := ih (by omega)
      rw [step n hn]
      refine ⟨update_invariant _ _ _ (active n hn) (high n hn),?_⟩
      rw [decreases _ _ _ (active n hn) (high n hn) a]
      omega
  exact (wait_zero _).mp (Nat.eq_zero_of_le_zero (inv 8 (by decide)).2)

theorem strict_boundaries :
    let mk := fun y n => Dispute.mk y n false .stuck 2 0
    stalled (mk 20 80) false 0 = false ∧ stalled (mk 19 81) false 0 = true ∧
    stalled (mk 80 20) false 0 = false ∧ stalled (mk 81 19) false 0 = true := by
  decide

end XRPL.RoundStall
