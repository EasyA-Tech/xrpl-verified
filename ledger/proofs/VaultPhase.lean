import LoanSchedule

/-! Parent close time and the two ends of a subscription window. -/
namespace XRPL.VaultPhase
open LoanSchedule (U32 U64 widen widen_nat)
open AmountWalk (Tree)
open FieldPolicy (read)
open FixedTable (sfSubscriptionDate sfRedemptionDate sfLEVersion)

def minimum : Nat := 180
def maximum : Nat := 30 * 31556952

inductive Phase where
  | noPhase | subscription | investment | redemption
  deriving DecidableEq, Repr

structure Dates where
  closed : Bool := false
  sub : Option U32 := none
  red : Option U32 := none
  deriving DecidableEq, Repr

def dates (t : Tree) : Dates :=
  ⟨LoanSchedule.closed t, (read t sfSubscriptionDate).map (BitVec.ofNat 32),
    (read t sfRedemptionDate).map (BitVec.ofNat 32)⟩

def fixed (t : Tree) :=
  BitVec.ofNat 8 ((read t sfLEVersion).getD 0) == 2

def expired (now : U32) (bound : Option U32) (inclusive : Bool) :=
  bound.any fun d => if inclusive then decide (d ≤ now) else decide (d < now)

def phase (now : U32) (d : Dates) :=
  if !d.closed then Phase.noPhase
  else if !expired now d.sub false then .subscription
  else if !expired now d.red true then .investment
  else .redemption

def gap (s r : U32) :=
  decide (s.toNat + minimum ≤ r.toNat) && decide (r.toNat < s.toNat + maximum)

def window (d : Dates) :=
  !d.closed || d.sub.any (fun s => d.red.any (gap s))

def Within (s r : U32) :=
  180 ≤ r.toNat - s.toNat ∧ r.toNat - s.toNat < 946708560

theorem duration (s r : U32) : gap s r = true ↔ Within s r := by
  simp [gap,Within,minimum,maximum]
  omega

theorem safe (s : U32) :
    s.toNat + maximum < 2^63 ∧ s.toNat + minimum < 2^63 := by
  have b := s.isLt
  simp [maximum,minimum]
  omega

theorem period (d : Dates) : window d = true ↔
    (d.closed = true → ∃ s r, d.sub = some s ∧ d.red = some r ∧ Within s r) := by
  cases h : d.closed <;> cases a : d.sub <;> cases b : d.red <;>
    simp [window,h,a,b,duration]

theorem open_iff (n : U32) (d : Dates) : phase n d = .noPhase ↔ d.closed = false := by
  cases z : d.closed <;> cases s : expired n d.sub false <;> cases r : expired n d.red true <;>
    simp [phase,z,s,r]

theorem subscription (n : U32) (d : Dates) : phase n d = .subscription ↔
    d.closed = true ∧ ∀ t ∈ d.sub, n ≤ t := by
  cases z : d.closed <;> cases s : d.sub <;> simp [phase,z,s,expired]
  split <;> simp_all <;> split <;> simp_all

theorem investment (n : U32) (d : Dates) : phase n d = .investment ↔
    d.closed = true ∧ (∃ s, d.sub = some s ∧ s < n) ∧ ∀ t ∈ d.red, n < t := by
  cases z : d.closed <;> cases s : d.sub <;> cases t : d.red <;>
    simp [phase,z,s,t,expired,BitVec.lt_def,BitVec.le_def] <;>
    (repeat' split) <;> simp_all <;> omega

theorem redemption (n : U32) (d : Dates) : phase n d = .redemption ↔
    d.closed = true ∧ (∃ s, d.sub = some s ∧ s < n) ∧ ∃ r, d.red = some r ∧ r ≤ n := by
  cases z : d.closed <;> cases s : d.sub <;> cases t : d.red <;>
    simp [phase,z,s,t,expired,BitVec.lt_def,BitVec.le_def] <;>
    (repeat' split) <;> simp_all <;> omega

theorem boundaries {s r : U32} (ok : gap s r = true) :
    let d : Dates := ⟨true,some s,some r⟩
    phase s d = .subscription ∧ phase r d = .redemption ∧
    ∀ n, phase n d = .investment ↔ s < n ∧ n < r := by
  have h := (duration s r).mp ok
  have lt : s < r := by unfold Within at h; rw [BitVec.lt_def]; omega
  simp [subscription,redemption,investment,lt]

def deposit (p : Phase) := p == .noPhase || p == .subscription
def loan (p : Phase) := p == .noPhase || p == .investment
def withdraw (p : Phase) := p != .investment

theorem choices (p : Phase) :
    (deposit p = true → withdraw p = true) ∧
    (deposit p = true ∧ loan p = true ↔ p = .noPhase) ∧
    (loan p = true ∧ withdraw p = true ↔ p = .noPhase) := by
  cases p <;> decide

theorem loan_window {n : U32} {d : Dates} (closed : d.closed = true) (accepted : window d = true)
    (go : loan (phase n d) = true) :
    ∃ s r, d.sub = some s ∧ d.red = some r ∧ Within s r ∧ s < n ∧ n < r := by
  obtain ⟨s,r,hs,hr,inside⟩ := (period d).mp accepted closed
  simp only [loan,Bool.or_eq_true,beq_iff_eq,open_iff,investment,hs,hr,closed] at go
  exact ⟨s,r,hs,hr,inside,by simpa using go⟩

end XRPL.VaultPhase
