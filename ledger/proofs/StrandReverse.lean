import Strand

/-! Local acceptance conditions for reverse, input- and output-limited steps. -/
namespace XRPL.StrandReverse
open Strand
open BookStep (Amounts)

variable {cfg : Config} {s : State} {f : Observe} {cap i target : Nat}
  {maximum : Option Nat} {dry mismatch : Failure} {ok : Bool}

def exceeds (maximum : Option Nat) (s : State) (i : Nat) :=
  i = 0 ∧ maximum.any (· < s.amount.pay) = true

theorem exceeds_iff : exceeds maximum s i ↔
    i = 0 ∧ ∃ n, maximum = some n ∧ n < s.amount.pay := by
  cases maximum <;> simp [exceeds]

theorem require_ok : (require s dry mismatch ok).reason = none ↔
    s.reason = none ∧ s.amount.get ≠ 0 ∧ ok = true := by
  cases h : s.reason <;> cases ok <;> by_cases z : s.amount.get = 0 <;>
    simp [require,h,z,failed]

theorem require_same (h : (require s dry mismatch ok).reason = none) :
    require s dry mismatch ok = s := by
  obtain ⟨live,positive,rfl⟩ := require_ok.mp h
  simp [require,live,positive]

theorem require_error (bad : s.reason.isSome = true) :
    require s dry mismatch ok = s := by simp [require,bad]

theorem require_dry (live : s.reason = none) (zero : s.amount.get = 0) :
    require s dry mismatch ok = failed s dry := by simp [require,live,zero]

theorem require_mismatch (live : s.reason = none) (positive : s.amount.get ≠ 0) :
    require s dry mismatch false = failed s mismatch := by simp [require,live,positive]

theorem reverse_error (h : s.reason.isSome = true) :
    adjust cfg f maximum s i target = s := by simp [adjust,h]

theorem reverse_dry (live : s.reason = none) (zero : s.amount.get = 0) :
    adjust cfg f maximum s i target = failed s .dryReverse := by simp [adjust,live,zero]

theorem capped (live : s.reason = none) (positive : s.amount.get ≠ 0)
    (over : cap < s.amount.pay) :
    adjust cfg f (some cap) s 0 target = inputLimit cfg f s cap := by
  simp [adjust,live,positive,over]

theorem shortage (live : s.reason = none) (positive : s.amount.get ≠ 0)
    (within : ¬exceeds maximum s i) (different : s.amount.get ≠ target) :
    adjust cfg f maximum s i target = retry cfg f s i := by
  unfold exceeds at within
  rw [adjust,if_neg (by simp [live]),if_neg positive,if_neg within,if_pos different]

theorem full (live : s.reason = none) (positive : s.amount.get ≠ 0)
    (within : ¬exceeds maximum s i) (same : s.amount.get = target) :
    adjust cfg f maximum s i target = s := by
  unfold exceeds at within
  rw [adjust,if_neg (by simp [live]),if_neg positive,if_neg within,if_neg (show ¬ s.amount.get ≠ target from fun h => h same)]

def supply (cfg : Config) (f : Observe) (s : State) (cap : Nat) :=
  invoke f {s with sandbox := cfg.base} 0 .forward cap

def repeatAt (cfg : Config) (f : Observe) (s : State) (i : Nat) :=
  invoke f {s with sandbox := cfg.base,funds := cfg.base} i .reverse s.amount.get

theorem input_ok : (inputLimit cfg f s cap).reason = none ↔
    let z := supply cfg f s cap
    z.reason = none ∧ z.amount.get ≠ 0 ∧ z.amount.pay = cap := by
  simp only [inputLimit,require_ok,limited,supply,beq_iff_eq]

theorem retry_ok : (retry cfg f s i).reason = none ↔
    let z := repeatAt cfg f s i
    z.reason = none ∧ z.amount.get ≠ 0 ∧ z.amount.get = s.amount.get := by
  simp only [retry,require_ok,limited,repeatAt,beq_iff_eq]

theorem resets (cfg : Config) (f : Observe) (s : State) (i cap : Nat) :
    (supply cfg f s cap).trace = s.trace ++
      [⟨0,.forward,cap,cfg.base,s.funds,s.steps[0]?.getD {},s.trace.length⟩] ∧
    (repeatAt cfg f s i).trace = s.trace ++
      [⟨i,.reverse,s.amount.get,cfg.base,cfg.base,s.steps[i]?.getD {},s.trace.length⟩] :=
  ⟨rfl,rfl⟩

theorem adjusted (success : (adjust cfg f maximum s i target).reason = none) :
    s.reason = none ∧ s.amount.get ≠ 0 ∧
    ((adjust cfg f maximum s i target = s ∧ ¬exceeds maximum s i ∧ s.amount.get = target) ∨
     (i = 0 ∧ ∃ n, maximum = some n ∧ n < s.amount.pay ∧
       (inputLimit cfg f s n).reason = none ∧ adjust cfg f maximum s i target = inputLimit cfg f s n) ∨
     (¬exceeds maximum s i ∧ s.amount.get ≠ target ∧ (retry cfg f s i).reason = none ∧
       adjust cfg f maximum s i target = retry cfg f s i)) := by
  cases live : s.reason with
  | some why =>
    rw [reverse_error (by simp [live]),live] at success
    contradiction
  | none =>
    by_cases zero : s.amount.get = 0
    · rw [reverse_dry live zero] at success
      contradiction
    refine ⟨rfl,zero,?_⟩
    by_cases over : exceeds maximum s i
    · obtain ⟨rfl,n,rfl,bad⟩ := exceeds_iff.mp over
      rw [capped live zero bad] at success
      exact .inr (.inl ⟨rfl,n,rfl,bad,success,capped live zero bad⟩)
    by_cases same : s.amount.get = target
    · exact .inl ⟨full live zero over same,over,same⟩
    rw [shortage live zero over same] at success
    exact .inr (.inr ⟨over,same,success,shortage live zero over same⟩)

end XRPL.StrandReverse
