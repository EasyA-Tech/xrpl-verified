import MPTSecretFinite
import MPTPolicy

/-! Common observation order for public and confidential token accounting.
    The two source visitors classify the same four phases. -/
namespace XRPL.MPTRows
open MPTFacts
open MPTSecretScan (Phase Item items expand active debit field clamp Metric)
open MPTSecretScan.Phase
open MPTSecretScan.Metric
open MPTSecretArithmetic (weight sum)
open InvariantMPTBalance (Legal cap total contribution assignment)
open MPTIndex (Issue)

def issuance (i : Item) := i.1 == oldIssuance || i.1 == newIssuance
def core (i : Item) : InvariantMPTBalance.Item :=
  ⟨MPTSecretScan.id i,!debit i,issuance i,if debit i then (prior i.2).side else (post i.2).side⟩

def sources (v : Row) : List Item :=
  (if oldToken v then [(oldHolding,v)] else []) ++
  (if oldIssue v then [(oldIssuance,v)] else [])

def targets (v : Row) : List Item :=
  (if newToken v then [(newHolding,v)] else []) ++
  (if newIssue v then [(newIssuance,v)] else [])

theorem phase_order (v : Row) : (expand v).Perm (sources v ++ targets v) := by
  unfold expand sources targets
  simp only [MPTSecretScan.phases,List.filter_cons,List.filter_nil,active]
  cases oldToken v <;> cases newToken v <;> cases oldIssue v <;> cases newIssue v <;>
    simp only [if_true,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,List.nil_append,
      List.cons_append,List.append_nil] <;>
    first | exact List.Perm.refl _ | exact List.Perm.swap .. | exact List.Perm.cons _ (.swap ..)

theorem old_side (v : Row) :
    (sources v).map core = InvariantMPTBalance.part (InvariantCleanup.source v.2.1) false
      (prior v).side := by
  simp only [sources,oldToken,oldIssue,InvariantMPTBalance.part,beq_iff_eq]
  by_cases h : InvariantCleanup.source v.2.1 = some 126
  · rw [h]; rfl
  · by_cases g : InvariantCleanup.source v.2.1 = some 127
    · rw [g]; rfl
    · rw [if_neg h,if_neg g,if_neg h,if_neg g]; rfl

theorem new_side (v : Row) :
    (targets v).map core = InvariantMPTBalance.part (some (InvariantCleanup.target v.2.1)) true
      (post v).side := by
  simp only [targets,newToken,newIssue,InvariantMPTBalance.part,beq_iff_eq,Option.some.injEq]
  by_cases h : InvariantCleanup.target v.2.1 = 126
  · rw [h]; rfl
  · by_cases g : InvariantCleanup.target v.2.1 = 127
    · rw [g]; rfl
    · rw [if_neg h,if_neg g,if_neg h,if_neg g]; rfl

def observations (rs : List Row) := InvariantMPTBalance.items (rs.map balance)

theorem perm (rs : List Row) :
    ((items rs).map core).Perm (observations rs) := by
  induction rs with
  | nil => exact List.Perm.nil
  | cons v rs ih =>
    have same := (phase_order v).map core
    rw [List.map_append,old_side,new_side] at same
    change ((expand v ++ items rs).map core).Perm
      (InvariantMPTBalance.observe (balance v) ++ observations rs)
    rw [List.map_append]; exact same.append ih

variable {rs : List Row} {xs : List Item} {k : Issue} {sub : Bool} {m : Metric} {i : Item}

theorem legal (ok : ∀ x ∈ observations rs, Legal x) (mem : i ∈ items rs) :
    Legal (core i) := ok _ ((perm rs).mem_iff.mp (List.mem_map_of_mem mem))

def locked (k : Issue) (sub : Bool) (i : Item) : Int :=
  if MPTSecretScan.id i == k && debit i == sub && !issuance i
  then ((core i).side.locked.getD 0).toNat else 0

def locks (k : Issue) (sub : Bool) (xs : List Item) := (xs.map (locked k sub)).sum

def lockChange (k : Issue) (xs : List Item) := locks k false xs - locks k true xs

theorem public_value (i : Item) :
    field i publicValue = if issuance i then 0 else (core i).side.amount := by
  rcases i with ⟨p,v⟩
  cases p <;> rfl

theorem issue_value (i : Item) :
    field i outstanding = if issuance i then (core i).side.outstanding else 0 := by
  rcases i with ⟨p,v⟩
  cases p <;> rfl

theorem clamp_zero : clamp 0 = 0 := by decide

theorem contribution_eq (good : Legal (core i)) (k : Issue) (sub : Bool) :
    contribution k (!sub) (core i) = weight k publicValue sub i + locked k sub i := by
  have h : ((!debit i) == (!sub)) = (debit i == sub) := by cases debit i <;> cases sub <;> rfl
  have held : issuance i = false → (core i).side.amount.toNat ≤ cap := by
    intro b
    simp only [Legal,show (core i).issuance = false from b,Bool.false_eq_true,if_false,
      InvariantMPTBalance.amount] at good
    omega
  rw [contribution,weight,public_value,locked]
  simp only [show (core i).terminal = !debit i from rfl,show (core i).id = MPTSecretScan.id i from rfl,
    show (core i).issuance = issuance i from rfl,h]
  cases a : MPTSecretScan.id i == k <;> cases b : debit i == sub <;> cases c : issuance i <;>
    simp only [Bool.true_and,Bool.false_and,Bool.and_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,Int.zero_add,Int.add_zero,clamp_zero]
  rw [MPTSecretScan.unclamped (held c),InvariantMPTBalance.amount,Int.natCast_add]

theorem contribution_le (k : Issue) (sub : Bool) (i : Item) :
    weight k publicValue sub i ≤ contribution k (!sub) (core i) := by
  have h : ((!debit i) == (!sub)) = (debit i == sub) := by cases debit i <;> cases sub <;> rfl
  rw [contribution,weight,public_value]
  simp only [show (core i).terminal = !debit i from rfl,show (core i).id = MPTSecretScan.id i from rfl,
    show (core i).issuance = issuance i from rfl,h]
  cases a : MPTSecretScan.id i == k <;> cases b : debit i == sub <;> cases c : issuance i <;>
    simp only [Bool.true_and,Bool.false_and,Bool.and_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,clamp_zero,Int.le_refl]
  rw [MPTSecretScan.clamped,InvariantMPTBalance.amount]
  omega

theorem sum_eq (ok : ∀ i ∈ xs, Legal (core i)) (k : Issue) (sub : Bool) :
    total k (!sub) (xs.map core) = sum k publicValue sub xs + locks k sub xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.map_cons,InvariantMPTBalance.total_cons,contribution_eq ok.1,ih ok.2,
      MPTSecretArithmetic.sum_cons]
    simp only [locks,List.map_cons,List.sum_cons]
    omega

theorem sum_le (xs : List Item) (k : Issue) (sub : Bool) :
    sum k publicValue sub xs ≤ total k (!sub) (xs.map core) := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    rw [List.map_cons,InvariantMPTBalance.total_cons,MPTSecretArithmetic.sum_cons]
    exact Int.add_le_add (contribution_le ..) ih

theorem public_net (ok : ∀ i ∈ observations rs, Legal i) (k : Issue) :
    InvariantMPTBalance.net k (observations rs) =
      MPTSecretScan.net k publicValue (items rs) + lockChange k (items rs) := by
  have h (s : Bool) : total k (!s) (observations rs) =
      sum k publicValue s (items rs) + locks k s (items rs) := by
    rw [← MPTPolicy.totals_reorder (perm rs)]
    exact sum_eq (fun _ m => legal ok m) _ _
  have before := h true
  have after := h false
  rw [Bool.not_true] at before
  rw [Bool.not_false] at after
  rw [InvariantMPTBalance.net,before,after,MPTSecretArithmetic.difference,lockChange]
  omega

def writes (k : Issue) (sub : Bool) (xs : List Item) :=
  MPTConservation.writes k (!sub) (xs.map core)

theorem issue_record (k : Issue) (sub : Bool) (i : Item) :
    assignment k (!sub) (core i) =
      (MPTSecretScan.id i == k && issuance i && debit i == sub) := by
  have h : ((!debit i) == (!sub)) = (debit i == sub) := by cases debit i <;> cases sub <;> rfl
  unfold assignment
  rw [show (core i).terminal = !debit i from rfl,h]; rfl

theorem unaffected (kind : m ≠ publicValue) (miss : assignment k (!sub) (core i) = false) :
    weight k m sub i = 0 := by
  rw [issue_record] at miss
  unfold weight
  split
  · next yes =>
    obtain ⟨h,b⟩ := (Bool.and_eq_true _ _).mp yes
    rw [h,b,Bool.true_and,Bool.and_true] at miss
    rcases i with ⟨p,x⟩
    cases m <;> cases p <;> first | contradiction | exact clamp_zero
  · rfl

theorem supply_entry (legalField : Legal (core i)) (k : Issue) (sub : Bool) :
    weight k outstanding sub i =
      if assignment k (!sub) (core i) then ((core i).side.outstanding.toNat : Int) else 0 := by
  cases yes : assignment k (!sub) (core i)
  · exact unaffected (by decide) yes
  · rw [issue_record] at yes
    obtain ⟨w,t⟩ := (Bool.and_eq_true _ _).mp yes
    obtain ⟨j,o⟩ := (Bool.and_eq_true _ _).mp w
    rw [weight,issue_value,j,t,o]
    simp only [Bool.true_and,if_true]
    simp only [Legal,show (core i).issuance = true from o,if_true] at legalField
    exact MPTSecretScan.unclamped legalField.1

theorem supply_eq (ok : ∀ i ∈ xs, Legal (core i)) (k : Issue) (sub : Bool) :
    sum k outstanding sub xs = MPTConservation.supply k (!sub) (xs.map core) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forall_mem_cons] at ok
    rw [MPTSecretArithmetic.sum_cons,List.map_cons,MPTConservation.supply_cons,
      supply_entry ok.1,ih ok.2]

theorem total_supply (good : ∀ i ∈ observations rs, Legal i)
    (unique : MPTConservation.Unique (observations rs)) (k : Issue) (sub : Bool) :
    sum k outstanding sub (items rs) = InvariantMPTBalance.read k (!sub) (observations rs) := by
  have pre := MPTPolicy.unique_reorder (perm rs).symm unique
  rw [supply_eq (fun i mem => legal good mem),
    ← MPTPolicy.read_reorder (perm rs) pre,MPTConservation.read_eq pre]

theorem outstanding_net (good : ∀ i ∈ observations rs, Legal i)
    (unique : MPTConservation.Unique (observations rs)) (k : Issue) :
    MPTSecretScan.net k outstanding (items rs) =
      InvariantMPTBalance.read k true (observations rs) -
      InvariantMPTBalance.read k false (observations rs) := by
  rw [MPTSecretArithmetic.difference,total_supply good unique,total_supply good unique]; rfl

theorem weight_bound (k : Issue) (m : Metric) (sub : Bool) (i : Item) :
    weight k m sub i ≤ (cap : Int) := by
  unfold weight; split
  · exact (MPTSecretScan.clamp_range _).2
  · decide

theorem issue_sum_le (kind : m ≠ publicValue) (k : Issue) (sub : Bool) (xs : List Item) :
    sum k m sub xs ≤ (writes k sub xs).length * (cap : Int) := by
  induction xs with
  | nil => simp [sum,writes,MPTConservation.writes]
  | cons i xs ih =>
    rw [MPTSecretArithmetic.sum_cons]
    unfold writes MPTConservation.writes at ih ⊢
    rw [List.map_cons,List.filter_cons]
    split
    · rw [List.length_cons,Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul,Int.add_comm]
      exact Int.add_le_add ih (weight_bound ..)
    · next no =>
      rw [unaffected kind (Bool.eq_false_iff.mpr no),Int.zero_add]; exact ih

theorem all_bounds (unique : MPTConservation.Unique (observations rs))
    (room : ∀ k t, total k t (observations rs) ≤ (cap : Int)) :
    ∀ k m sub, sum k m sub (items rs) ≤ (cap : Int) := by
  intro k m sub
  by_cases h : m = publicValue
  · rw [h]
    apply Int.le_trans (sum_le (items rs) k sub)
    rw [MPTPolicy.totals_reorder (perm rs)]
    exact room k _
  · apply Int.le_trans (issue_sum_le h k sub (items rs))
    have n : (writes k sub (items rs)).length ≤ 1 :=
      MPTPolicy.unique_reorder (perm rs).symm unique k _
    unfold cap; omega

end XRPL.MPTRows
