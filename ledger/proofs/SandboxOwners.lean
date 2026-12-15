import Sandbox

namespace XRPL.SandboxOwners

open Sandbox

theorem count_width (x : Counts) : count x < 2^32 := by
  unfold count
  omega

theorem count_signed (x : Counts) :
    (count x : Int) = max 0 (min (2^32-1)
      ((x.owner : Int) - x.sponsored + x.sponsoring)) := by
  unfold count
  omega

theorem count_word (x : Counts) (u : x.owner < 2^32) (v : x.sponsored < 2^32)
    (w : x.sponsoring < 2^32) :
    let n := (x.owner : Int) - x.sponsored + x.sponsoring
    (-(2^63)) ≤ n ∧ n < 2^63 := by
  dsimp
  omega

theorem strict (x : Counts) : ¬smaller x x := by simp [smaller]

theorem trans {x y z : Counts} (h : smaller x y) (k : smaller y z) : smaller x z := by
  unfold smaller at *
  omega

theorem complete (x y : Counts) (h : ¬smaller x y) (k : ¬smaller y x) : x = y := by
  cases x
  cases y
  unfold smaller at *
  simp only at h k
  congr 1 <;> omega

theorem opposite {x y : Counts} (h : smaller x y) : ¬smaller y x :=
  fun k => strict x (trans h k)

theorem commute (x y : Counts) : top x y = top y x := by
  unfold top
  split
  next h => simp [opposite h]
  next h =>
    split
    · rfl
    · exact complete _ _ h (by assumption)

theorem identical (x : Counts) : top x x = x := by simp [top]

theorem above (x y : Counts) : ¬smaller (top x y) x := by
  unfold top
  split
  · exact opposite (by assumption)
  · exact strict _

theorem bounded (x y z : Counts) : ¬smaller z (top x y) ↔ ¬smaller z x ∧ ¬smaller z y := by
  unfold top
  split
  next h => exact ⟨fun g => ⟨fun j => g (trans j h),g⟩,And.right⟩
  next h =>
    have m : y = x ∨ smaller y x := by
      by_cases q : smaller y x
      · exact .inr q
      · exact .inl (complete y x q h)
    rcases m with rfl|m
    · simp
    · exact ⟨fun g => ⟨g,fun j => g (trans j m)⟩,And.left⟩

theorem assoc (x y z : Counts) : top (top x y) z = top x (top y z) := by
  have h (a : Counts) : ¬smaller a (top (top x y) z) ↔ ¬smaller a (top x (top y z)) := by
    simp only [bounded,and_assoc]
  exact complete _ _ ((h _).mp (strict _)) ((h _).mpr (strict _))

theorem numeric (x y : Counts) : count (top x y) = max (count x) (count y) := by
  unfold top
  split <;> unfold smaller at * <;> omega

theorem threshold (s : List Table) (a : Nat) (now limit : Counts) :
    ¬smaller limit (owner s a now) ↔ ¬smaller limit now ∧
      ∀ t ∈ s, ∀ n, t.counts a = some n → ¬smaller limit n := by
  induction s generalizing now with
  | nil => simp [owner]
  | cons t s ih =>
    unfold owner at *
    cases h : t.counts a <;> simp [h,ih,bounded,and_assoc]

theorem count_limit (s : List Table) (a : Nat) (now : Counts) (limit : Nat) :
    count (owner s a now) ≤ limit ↔ count now ≤ limit ∧
      ∀ t ∈ s, ∀ n, t.counts a = some n → count n ≤ limit := by
  induction s generalizing now with
  | nil => simp [owner]
  | cons t s ih =>
    unfold owner at *
    cases h : t.counts a <;> simp [h,ih,numeric,Nat.max_le,and_assoc]

theorem dominates (s : List Table) (a : Nat) (now : Counts) :
    count now ≤ count (owner s a now) :=
  ((count_limit s a now _).mp (Nat.le_refl _)).1

end XRPL.SandboxOwners
