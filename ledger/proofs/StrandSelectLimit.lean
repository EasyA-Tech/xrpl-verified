import Std

/-! Limit output using the projected QualityFunction and Number conversions.
The within comparison observes the post-conversion amount first. -/
namespace XRPL.StrandSelectLimit

structure Target where
  rounded : Nat
  down : Nat
  above : Bool
  meets : Bool
  deriving DecidableEq, Repr

structure Curve where
  constant : Bool
  projected : Nat → Option Target
  within : Nat → Nat → Bool

def convert (v2 integral : Bool) (t : Target) : Nat :=
  if integral && v2 && t.above && !t.meets then t.down else t.rounded

def limitOut (v2 integral : Bool) (q : Option Curve) (remaining limit : Nat) : Nat :=
  match q with
  | none => remaining
  | some c =>
    if c.constant then remaining
    else match c.projected limit with
      | none => remaining
      | some t =>
        let out := convert v2 integral t
        if c.within out remaining then remaining else min out remaining

theorem le_remaining (v2 integral : Bool) (q : Option Curve) (remaining limit : Nat) :
    limitOut v2 integral q remaining limit ≤ remaining := by
  unfold limitOut
  repeat' first | split | dsimp only | omega

variable {v2 integral : Bool} {q : Option Curve} {c : Curve} {t : Target}
    {remaining limit : Nat}

theorem downward (fixed : v2 = true) (coins : integral = true)
    (roundUp : t.above = true) (miss : t.meets = false) :
    convert v2 integral t = t.down := by simp [convert,fixed,coins,roundUp,miss]

theorem ordinary (keep :
    integral = false ∨ v2 = false ∨ t.above = false ∨ t.meets = true) :
    convert v2 integral t = t.rounded := by
  rcases keep with h | h | h | h <;> simp [convert,h]

theorem absent : limitOut v2 integral none remaining limit = remaining := rfl

theorem constant (h : c.constant = true) :
    limitOut v2 integral (some c) remaining limit = remaining := by simp [limitOut,h]

theorem no_target (h : c.projected limit = none) :
    limitOut v2 integral (some c) remaining limit = remaining := by simp [limitOut,h]

theorem reduced_iff : limitOut v2 integral q remaining limit < remaining ↔
    ∃ c t, q = some c ∧ c.constant = false ∧ c.projected limit = some t ∧
      c.within (convert v2 integral t) remaining = false ∧
      convert v2 integral t < remaining := by
  cases q with
  | none => simp [limitOut]
  | some c =>
    cases h : c.constant <;> cases p : c.projected limit <;> simp [limitOut,h,p]
    next t =>
      cases eq : c.within (convert v2 integral t) remaining <;> simp [eq] <;> omega

theorem reduction (nonconst : c.constant = false) (hit : c.projected limit = some t)
    (far : c.within (convert v2 integral t) remaining = false)
    (smaller : convert v2 integral t ≤ remaining) :
    limitOut v2 integral (some c) remaining limit = convert v2 integral t := by
  simp [limitOut,nonconst,hit,far,Nat.min_eq_left smaller]

/-- Exact-rational specialization of AMMHelpers.h 152–164. -/
def relative (out remaining : Nat) : Bool :=
  out == remaining || decide (10^9 * (max out remaining - min out remaining) < max out remaining)

theorem relative_iff {out : Nat} (h : out < remaining) :
    relative out remaining = true ↔ 10^9 * (remaining - out) < remaining := by
  simp [relative,Nat.max_eq_right (Nat.le_of_lt h),Nat.min_eq_left (Nat.le_of_lt h),Nat.ne_of_lt h]

theorem rational_cut (obs : c.within = relative) (dynamic : c.constant = false)
    (someOut : c.projected limit = some t) :
    limitOut v2 integral (some c) remaining limit < remaining ↔
    convert v2 integral t < remaining ∧ 10^9 * (remaining - convert v2 integral t) ≥ remaining := by
  rw [reduced_iff]
  simp [obs,dynamic,someOut]
  by_cases h : convert v2 integral t < remaining
  · rw [Bool.eq_false_iff,Ne,relative_iff h]
    omega
  simp [h]

def single (v2 integral : Bool) (quality : Nat → Option Curve) (cur : List Nat)
    (remaining : Nat) (limit : Option Nat) : Nat :=
  match cur,limit with
  | [s],some b => limitOut v2 integral (quality s) remaining b
  | _,_ => remaining

theorem single_le (quality : Nat → Option Curve) (cur : List Nat) (l : Option Nat) :
    single v2 integral quality cur remaining l ≤ remaining := by
  unfold single
  split
  · exact le_remaining _ _ _ _ _
  exact Nat.le_refl _

theorem single_changed {quality : Nat → Option Curve} {cur : List Nat} {l : Option Nat}
    (changed : single v2 integral quality cur remaining l ≠ remaining) :
    ∃ s b, cur = [s] ∧ l = some b ∧ limitOut v2 integral (quality s) remaining b < remaining := by
  unfold single at changed
  split at changed
  next s b =>
    exact ⟨s,b,rfl,rfl,Nat.lt_of_le_of_ne (le_remaining _ _ _ _ _) changed⟩
  contradiction

end XRPL.StrandSelectLimit
