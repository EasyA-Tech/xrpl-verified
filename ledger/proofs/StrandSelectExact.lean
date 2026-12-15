import StrandSelectCurve

/-! Integral optimum for the exact linear average-quality profile.
Slope is represented by its positive magnitude. A common positive
scale is used for the intercept, slope magnitude and target quality. -/
namespace XRPL.StrandSelectExact
open StrandSelectLimit (Target Curve convert limitOut relative)

structure Line where
  slope : Nat
  intercept : Nat
  goal : Nat
  deriving DecidableEq, Repr

def Valid (x : Line) := 0 < x.slope ∧ x.goal < x.intercept

def meets (x : Line) (n : Nat) := n*x.slope + x.goal ≤ x.intercept

def floor (x : Line) := (x.intercept - x.goal) / x.slope

def sample (x : Line) (rounded : Nat) : Target :=
  ⟨rounded,floor x,decide (x.intercept - x.goal < rounded*x.slope),
    decide (rounded*x.slope + x.goal ≤ x.intercept)⟩

variable {x : Line} {n rounded remaining limit : Nat} {c : Curve}

theorem feasible (valid : Valid x) : meets x n ↔ n ≤ floor x := by
  rw [floor,Nat.le_div_iff_mul_le valid.1,meets]
  have := valid.2
  omega

theorem optimum (valid : Valid x) : meets x (floor x) ∧
    ∀ n, floor x < n → ¬ meets x n := by
  simp [feasible valid]

theorem convert_exact (valid : Valid x) (aboveFloor : floor x ≤ rounded) :
    convert true true (sample x rounded) = floor x := by
  rcases Nat.lt_or_eq_of_le aboveFloor with lt | eq
  · have miss := (optimum valid).2 rounded lt
    have h := valid.2
    have up : x.intercept - x.goal < rounded*x.slope := by unfold meets at miss; omega
    unfold meets at miss
    simp [convert,sample,up,miss]
  subst rounded
  have hit := (optimum valid).1
  unfold meets at hit
  simp [convert,sample,hit]

theorem exact_limit (valid : Valid x) (aboveFloor : floor x ≤ rounded)
    (dynamic : c.constant = false) (obs : c.projected limit = some (sample x rounded)) :
    limitOut true true (some c) remaining limit =
      if c.within (floor x) remaining then remaining else min (floor x) remaining := by
  simp [limitOut,dynamic,obs,convert_exact valid aboveFloor]

theorem largest (valid : Valid x) (aboveFloor : floor x ≤ rounded)
    (dynamic : c.constant = false) (obs : c.projected limit = some (sample x rounded))
    (far : c.within (floor x) remaining = false) :
    ∀ n, n ≤ limitOut true true (some c) remaining limit ↔ n ≤ remaining ∧ meets x n := by
  intro n
  rw [exact_limit valid aboveFloor dynamic obs,if_neg (by simp [far]),feasible valid]
  omega

theorem tolerance_override (valid : Valid x) (aboveFloor : floor x ≤ rounded)
    (dynamic : c.constant = false) (obs : c.projected limit = some (sample x rounded))
    (rational : c.within = relative) (tooMuch : ¬ meets x remaining) :
    limitOut true true (some c) remaining limit = remaining ↔
      10^9 * (remaining - floor x) < remaining := by
  rw [feasible valid] at tooMuch
  have below : floor x < remaining := by omega
  rw [exact_limit valid aboveFloor dynamic obs,rational,← StrandSelectLimit.relative_iff below]
  rw [Nat.min_eq_left (Nat.le_of_lt below)]
  split <;> simp_all [Nat.ne_of_lt below]

theorem example_override :
    let x := ({slope := 1,intercept := 1000000001,goal := 1} : Line)
    let c : Curve := ⟨false,fun _ => some (sample x 1000000000),relative⟩
    limitOut true true (some c) 1000000001 1 = 1000000001 ∧
      1000000000*x.slope+x.goal ≤ x.intercept ∧
      x.intercept < 1000000001*x.slope+x.goal := by decide

end XRPL.StrandSelectExact
