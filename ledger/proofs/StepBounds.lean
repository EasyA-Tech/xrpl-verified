import StepPass

/-! Safety of one callback. The forward cache adjustment can change
    both sides, while preserving the original offer and fee-rate keys. -/
namespace XRPL.StepBounds
open StepPass
open StepTotal (plus valid fits)
open BookStep (Math Amounts Call limitStepOut limitStepIn)
open BookStepLimits (Same)

variable {m : Math} {a : Item} {p u : Use} {c : Config} {x cache : Amounts}
  {left : Nat} {token : Bool}

theorem bounded_iff : bounded x = true ↔ valid x := by simp [bounded,valid,fits]

theorem reverse_ok (hit : reverse m token x left a = .take u) :
    Same a.call u.adjusted ∧ valid (plus x u.adjusted.step) ∧
    u.adjusted.step.get = min left a.call.step.get ∧ u.corrected = false ∧
    u.more = (if a.call.step.get ≤ left then !a.call.limited else a.fullyConsumed) := by
  rw [reverse] at hit
  split at hit
  · next fits' =>
    split at hit
    · next ok =>
      cases hit
      exact ⟨⟨rfl,rfl,rfl⟩,bounded_iff.mp ok,(Nat.min_eq_right fits').symm,rfl,(if_pos fits').symm⟩
    contradiction
  next short =>
    split at hit
    · contradiction
    next z cut =>
      split at hit
      · next ok =>
        cases hit
        obtain ⟨same,get,_⟩ := BookStepLimits.output cut
        exact ⟨same,bounded_iff.mp ok,get,rfl,(if_neg short).symm⟩
      contradiction

theorem correct_cases (hit : correct m token x cache left a p = .take u) :
    valid (plus x p.adjusted.step) ∧ u.more = p.more ∧
    (u = p ∨ (cache.get < x.get + p.adjusted.step.get ∧
      x.pay + p.adjusted.step.pay ≤ cache.pay ∧ x.get ≤ cache.get ∧
      Same a.call u.adjusted ∧ u.corrected = true ∧ u.adjusted.step.pay = left ∧
      x.get + u.adjusted.step.get = cache.get)) := by
  simp only [correct] at hit
  split at hit
  · contradiction
  next fit =>
    have h : valid (plus x p.adjusted.step) := bounded_iff.mp (by simpa using fit)
    refine ⟨h,?_⟩
    split at hit
    · next cmp =>
      split at hit
      · contradiction
      next enough =>
        split at hit
        · contradiction
        next z cut =>
          split at hit
          · cases hit
            have same := (BookStepLimits.output cut).1
            exact ⟨rfl,.inr ⟨cmp.1,cmp.2,Nat.le_of_not_gt enough,same,rfl,rfl,
              Nat.add_sub_of_le (Nat.le_of_not_gt enough)⟩⟩
          cases hit
          exact ⟨rfl,.inl rfl⟩
    cases hit
    exact ⟨rfl,.inl rfl⟩

def Safe (x cache : Amounts) (left : Nat) (a : Item) (u : Use) :=
  Same a.call u.adjusted ∧ valid (plus x u.adjusted.step) ∧ u.adjusted.step.pay ≤ left ∧
    (u.corrected = true → u.adjusted.step.pay = left ∧ x.get + u.adjusted.step.get = cache.get) ∧
    (u.corrected = false → u.adjusted.step.pay = min left a.call.step.pay)

theorem correct_ok (room : fits (x.pay + left)) (same : Same a.call p.adjusted)
    (pay : p.adjusted.step.pay = min left a.call.step.pay) (no : p.corrected = false)
    (hit : correct m token x cache left a p = .take u) : Safe x cache left a u := by
  obtain ⟨ok,_,choice⟩ := correct_cases hit
  rcases choice with rfl|⟨cmp,_,_,s,y,cost,out⟩
  · exact ⟨same,ok,Nat.le_trans (Nat.le_of_eq pay) (Nat.min_le_left ..),fun h => (Bool.false_ne_true (no.symm.trans h)).elim,
      fun _ => pay⟩
  refine ⟨s,⟨?_,?_⟩,Nat.le_of_eq cost,fun _ => ⟨cost,out⟩,fun h => (Bool.false_ne_true (h.symm.trans y)).elim⟩
  · change fits (x.pay + u.adjusted.step.pay)
    rwa [cost]
  · change fits (x.get + u.adjusted.step.get)
    rw [out]
    exact Nat.lt_trans cmp ok.2

theorem forward_ok (room : fits (x.pay + left))
    (hit : forward m token x cache left a = .take u) :
    Safe x cache left a u ∧
    u.more = ((decide (a.call.step.pay ≤ left) && !a.call.limited) || a.fullyConsumed) := by
  rw [forward] at hit
  split at hit
  · next full =>
    refine ⟨correct_ok room ⟨rfl,rfl,rfl⟩ (Nat.min_eq_right full).symm rfl hit,?_⟩
    rw [(correct_cases hit).2.1]
    simp [full]
  next cut =>
    split at hit
    · contradiction
    next z bound =>
      obtain ⟨same,pay,_⟩ := BookStepLimits.input bound
      refine ⟨correct_ok room same pay rfl hit,?_⟩
      rw [(correct_cases hit).2.1]
      simp [cut]

theorem next (limit : fits c.target) (le : StepPass.measure c.direction x ≤ c.target)
    (hit : action m c x a = .take u) :
    Same a.call u.adjusted ∧ valid (plus x u.adjusted.step) ∧
    StepPass.measure c.direction (plus x u.adjusted.step) ≤ c.target ∧
    (StepPass.measure c.direction (plus x u.adjusted.step) = c.target ∨
      u.adjusted = a.call) := by
  simp only [action,remaining] at hit
  split at hit
  · contradiction
  split at hit
  · next dir =>
    rw [dir,StepPass.measure] at le
    simp only [dir,StepPass.measure] at hit ⊢
    obtain ⟨same,ok,z,_⟩ := reverse_ok hit
    refine ⟨same,ok,?_,?_⟩
    · simp only [plus]; omega
    by_cases full : a.call.step.get ≤ c.target - x.get
    · rw [reverse,if_pos full] at hit
      split at hit
      · cases hit; right; rfl
      contradiction
    left; simp only [plus]; omega
  next cache dir =>
    rw [dir,StepPass.measure] at le
    simp only [dir,StepPass.measure] at hit ⊢
    have cap : fits (x.pay+(c.target-x.pay)) := by
      rwa [Nat.add_sub_of_le le]
    obtain ⟨⟨same,ok,cost,yes,no⟩,_⟩ := forward_ok cap hit
    refine ⟨same,ok,?_,?_⟩
    · simp only [plus]; omega
    cases corr : u.corrected with
    | true =>
      have := (yes corr).1
      left; simp only [plus]; omega
    | false =>
      have := no corr
      by_cases full : a.call.step.pay ≤ c.target - x.pay
      · rw [forward,if_pos full] at hit
        rcases (correct_cases hit).2.2 with rfl|⟨_,_,_,_,y,_⟩
        · right; rfl
        exact (Bool.false_ne_true (corr.symm.trans y)).elim
      left; simp only [plus]; omega

end XRPL.StepBounds
