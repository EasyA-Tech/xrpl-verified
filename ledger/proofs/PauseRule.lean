import Std

/-! Pause conditions in Consensus::phaseEstablish. The observation form
    makes the timing guarantees independent of floating-point details. -/
namespace XRPL.PauseRule

structure Validation where
  now : Nat
  seen : Nat
  sequence : Nat
  deriving Repr

inductive Status where
  | online | lagging | offline
  deriving DecidableEq, Repr

/-- One optional observation per trusted node after current() filtering.
    A validation exactly 20 seconds old is excluded. -/
def status (working : Nat) : Option Validation → Status
  | none => .offline
  | some v =>
    if v.now < v.seen + 20 then
      if working > v.sequence then .lagging else .online
    else .offline

theorem lagging_iff (working : Nat) (v : Option Validation) :
    status working v = .lagging ↔
      ∃ obs, v = some obs ∧ obs.now < obs.seen + 20 ∧ obs.sequence < working := by
  cases v <;> simp [status]
  split <;> simp_all <;> omega

theorem offline_iff (working : Nat) (v : Option Validation) :
    status working v = .offline ↔ ∀ obs, v = some obs → obs.seen + 20 ≤ obs.now := by
  cases v <;> simp [status]
  split <;> simp_all <;> omega

structure Counts where
  total : Nat
  lagging : Nat
  offline : Nat
  deriving Repr

def counts (xs : List Status) : Counts :=
  ⟨xs.length,xs.count .lagging,xs.count .offline⟩

def current (c : Counts) := c.total - (c.lagging + c.offline)

theorem partition (xs : List Status) :
    xs.count .lagging + xs.count .offline + xs.count .online = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.count_cons] <;> omega

theorem current_eq (xs : List Status) :
    current (counts xs) = xs.count .online ∧
    (counts xs).lagging + (counts xs).offline ≤ (counts xs).total := by
  have h := partition xs
  simp only [current,counts]
  omega

/-- A finite-value, nearest-even, binary32 calculation in units of 2^-149.
    The implementation connection assumes the stated floating-point mode
    and finite intermediates. The progress proof accepts arbitrary observed
    comparison bits as well. -/
def unitScale : Nat := 2^149

def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2*r < d then q else if 2*r > d then q+1 else if q%2 = 0 then q else q+1

theorem nearest_error (n d : Nat) (pos : 0 < d) :
    2*n ≤ 2*(d * nearest n d) + d ∧ 2*(d * nearest n d) ≤ 2*n+d := by
  have h := Nat.mod_add_div n d
  have r := Nat.mod_lt n pos
  dsimp only [nearest]
  split
  · omega
  split
  · rw [Nat.mul_add,Nat.mul_one]
    omega
  split
  · omega
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem nearest_even (n d : Nat) (tie : 2*(n%d) = d) :
    nearest n d % 2 = 0 := by
  simp [nearest,tie]
  split <;> omega

def ulp (n d : Nat) := 2 ^ ((n/d).log2 - 23)

def fp (n : Int) (d : Nat) : Int :=
  let step := ulp n.natAbs d
  let magnitude := nearest n.natAbs (d * step) * step
  if n < 0 then -(magnitude : Int) else magnitude

def fromCount (n : Nat) := fp (n * unitScale : Nat) 1

def ratio (a b : Nat) : Int :=
  fp (fromCount a * unitScale) (fromCount b).natAbs

inductive Arithmetic where
  | separate
  | fused
  | observed (comparison : Bool)
  deriving Repr

def middle (arith : Arithmetic) (n q phase active : Nat) : Bool :=
  let qr := ratio q n
  let dissent := fp (fromCount 1 - qr) 1
  let term := dissent * ratio phase 4
  match arith with
  | .separate => decide (ratio active n < fp (qr + fp term unitScale) 1)
  | .fused => decide (ratio active n < fp (qr * unitScale + term) unitScale)
  | .observed b => b

structure Input where
  working : Nat
  validated : Nat
  quorum : Nat
  trusted : List (Option Validation)
  validator : Bool
  haveValidated : Bool
  arithmetic : Arithmetic := .separate
  deriving Repr

def ahead (a : Input) := a.working - min a.validated a.working

def phase (a : Input) := (ahead a - 1) % 5

def summary (a : Input) := counts (a.trusted.map (status a.working))

/-- The size_t subtraction on a 64-bit target. -/
def allowance (n q : Nat) := if q ≤ n then n - q else 2^64 + n - q

def threshold (arith : Arithmetic) (c : Counts) (q p : Nat) : Bool :=
  if p = 0 then decide (c.lagging + c.offline > allowance c.total q)
  else if p = 4 then true
  else middle arith c.total q p (current c)

def pause (ms : Nat) (a : Input) : Bool :=
  let c := summary a
  if ahead a = 0 ∨ c.lagging = 0 ∨ c.total = 0 ∨ !a.validator ∨
      !a.haveValidated ∨ ms > 15000 then false
  else threshold a.arithmetic c a.quorum (phase a)

def Possible (ms : Nat) (a : Input) : Prop :=
  a.validated < a.working ∧ 0 < (summary a).lagging ∧ 0 < (summary a).total ∧
  a.validator = true ∧ a.haveValidated = true ∧ ms ≤ 15000

theorem pause_iff (ms : Nat) (a : Input) :
    pause ms a = true ↔ Possible ms a ∧
      threshold a.arithmetic (summary a) a.quorum (phase a) = true := by
  have h : ahead a = 0 ↔ a.working ≤ a.validated := by unfold ahead; omega
  simp [pause,Possible,h,Nat.pos_iff_ne_zero,and_assoc]

theorem ends (ms : Nat) (a : Input) (late : 15000 < ms) : pause ms a = false := by
  simp [pause,late]

theorem laggard_required (ms : Nat) (a : Input)
    (noneLagging : (summary a).lagging = 0) : pause ms a = false := by
  simp [pause,noneLagging]

theorem phase_zero (ms : Nat) (a : Input) (p : phase a = 0)
    (valid : a.quorum ≤ (summary a).total) :
    pause ms a = true ↔ Possible ms a ∧ current (summary a) < a.quorum := by
  have bound : (summary a).lagging + (summary a).offline ≤ (summary a).total :=
    (current_eq _).2
  simp [pause_iff,p,threshold,allowance,valid,current]
  omega

theorem phase_zero_oversized (ms : Nat) (a : Input) (p : phase a = 0)
    (large : (summary a).total < a.quorum) (fit : a.quorum < 2^64) :
    pause ms a = false := by
  have bound : (summary a).lagging + (summary a).offline ≤ (summary a).total :=
    (current_eq _).2
  apply Bool.eq_false_iff.mpr
  simp [pause_iff,p,threshold,allowance,Nat.not_le.mpr large]
  omega

theorem phase_four (ms : Nat) (a : Input) (p : phase a = 4) :
    pause ms a = true ↔ Possible ms a := by
  simp [pause_iff,p,threshold]

theorem phase_middle (ms : Nat) (a : Input) (p : 0 < phase a) (q : phase a < 4) :
    pause ms a = true ↔ Possible ms a ∧
      middle a.arithmetic (summary a).total a.quorum (phase a) (current (summary a)) = true := by
  simp [pause_iff,threshold,Nat.ne_of_gt p,Nat.ne_of_lt q]

theorem cycle (a : Input) : phase a < 5 := Nat.mod_lt _ (by decide)

theorem boundary :
    let a : Input := ⟨105,100,1,[some ⟨50,45,104⟩],true,true,.separate⟩
    pause 15000 a = true ∧ pause 15001 a = false ∧
    status 105 (some ⟨50,30,104⟩) = .offline := by
  decide

end XRPL.PauseRule
