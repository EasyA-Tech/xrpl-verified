import MPTConservation

/-! Consequences of the amendment and transaction gates, and invariance
    of the public decision under reordering uniquely addressed records. -/
namespace XRPL.MPTPolicy
open InvariantMPTBalance
open MPTConservation
open Activation (Rules Active)
open AmendmentTable (featureMPTokensV2 fixCleanup3_4_0)

variable {r : Rules} {tx : Nat} {rc : Int} {k : ID}
  {rs us : List Row} {xs ys : List Item} {i : Item}

theorem exempt : tx ∈ confidential ↔ 85 ≤ tx ∧ tx ≤ 93 ∧ tx ≠ 90 ∧ tx ≠ 91 := by
  simp [confidential]; omega

theorem confidential_pass (skip : tx ∈ confidential) :
    check r tx rc rs = true := check_iff.mpr (fun must => (must.1 skip).elim)

theorem log_only (off : ¬ Active r fixCleanup3_4_0.id)
    (legacy : ¬ Active r featureMPTokensV2.id) : check r tx rc rs = true := by
  simp [check_iff,Required,off,legacy]

theorem failure_bypass (off : ¬ Active r fixCleanup3_4_0.id) (failed : rc ≠ 0) :
    check r tx rc rs = true := by simp [check_iff,Required,off,failed]

theorem success (regular : tx ∉ confidential) :
    check r tx 0 rs = true ↔
    ((Active r fixCleanup3_4_0.id ∨ Active r featureMPTokensV2.id) → Good 0 rs) := by
  simp [check_iff,Required,regular]

theorem failure (regular : tx ∉ confidential) (failed : rc ≠ 0) :
    check r tx rc rs = true ↔
    (Active r fixCleanup3_4_0.id → (∀ i ∈ items rs, Legal i) ∧
      ∀ id, read id true (items rs) = read id false (items rs) ∧
        total id true (items rs) = total id false (items rs)) := by
  rw [check_iff,Required]
  simp only [regular,true_and,failed,false_and,or_false,Good]
  have eq (id : ID) : Balanced rc (items rs) id ↔
      read id true (items rs) = read id false (items rs) ∧
        total id true (items rs) = total id false (items rs) := by
    rw [Balanced,imp_iff_right failed,net]; omega
  simp [eq]

theorem per_id (good : Good rc rs) (k : ID) :
    total k true (items rs) - total k false (items rs) =
      read k true (items rs) - read k false (items rs) := by
  have delta := (good.2 k).1
  unfold net at delta
  omega

theorem no_issuance (good : Good rc rs) (empty : ∀ t, writes k t (items rs) = []) :
    total k true (items rs) = total k false (items rs) := by
  have eq := per_id good k
  rw [no_write (empty true),no_write (empty false)] at eq
  omega

theorem magnitude (good : Good rc rs) (k : ID) :
    -(cap : Int) ≤ net k (items rs) ∧ net k (items rs) ≤ (cap : Int) := by
  have before := read_range (v := 0) (by simp) k false good.1
  have terminal := read_range (v := 0) (by simp) k true good.1
  have exactChange := (good.2 k).1
  omega

theorem locked_limit (good : Good rc rs) (mem : i ∈ items rs) (holding : i.issuance = false) :
    i.side.amount.toNat ≤ cap ∧ (i.side.locked.getD 0).toNat ≤ cap - i.side.amount.toNat := by
  have legal := good.1 i mem
  simp only [Legal,holding,Bool.false_eq_true,if_false,amount] at legal
  omega

theorem issue_limit (good : Good rc rs) (mem : i ∈ items rs)
    (issue : i.issuance = true) (terminal : i.terminal = true) :
    i.side.outstanding.toNat ≤ min cap (ceiling i.side).toNat := by
  have legal := good.1 i mem
  simp only [Legal,issue,terminal,if_true,forall_const] at legal
  omega

theorem reject_bad_item (required : Required r tx rc) (mem : i ∈ items rs) (bad : ¬Legal i) :
    check r tx rc rs = false := by
  apply Bool.eq_false_iff.mpr
  exact fun pass => bad ((check_iff.mp pass required).1 i mem)

theorem reject_delta (required : Required r tx rc)
    (bad : read k true (items rs) ≠ read k false (items rs) + net k (items rs)) :
    check r tx rc rs = false := by
  apply Bool.eq_false_iff.mpr
  exact fun pass => bad ((check_iff.mp pass required).2 k).1

theorem sum_reorder {a b : List Int} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem unique_reorder (p : xs.Perm ys) (u : Unique xs) : Unique ys := by
  intro k t
  rw [writes,← (p.filter (assignment k t)).length_eq]
  exact u k t

theorem totals_reorder (p : xs.Perm ys) (k : ID) (t : Bool) :
    total k t xs = total k t ys := sum_reorder (p.map _)

theorem read_reorder (p : xs.Perm ys) (u : Unique xs) (k : ID) (t : Bool) :
    read k t xs = read k t ys := by
  rw [read_eq u,read_eq (unique_reorder p u)]
  exact sum_reorder ((p.filter _).map _)

theorem reorder (perm : rs.Perm us) (u : Unique (items rs)) :
    check r tx rc rs = check r tx rc us := by
  have p : (items rs).Perm (items us) := perm.flatMap_right observe
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,Good,Balanced,net,totals_reorder p,read_reorder p u,p.mem_iff]

theorem finite_reorder (perm : rs.Perm us) (u : Unique (items rs))
    (bound : ∀ id t, total id t (items rs) ≤ (cap : Int)) :
    MPTArithmetic.finite r tx rc rs = MPTArithmetic.finite r tx rc us := by
  have also : ∀ id t, total id t (items us) ≤ (cap : Int) := by
    intro id t
    rw [← totals_reorder (show (items rs).Perm (items us) from perm.flatMap_right observe)]
    exact bound id t
  rw [MPTArithmetic.equivalent (MPTArithmetic.sufficient bound),
    MPTArithmetic.equivalent (MPTArithmetic.sufficient also),reorder perm u]

end XRPL.MPTPolicy
