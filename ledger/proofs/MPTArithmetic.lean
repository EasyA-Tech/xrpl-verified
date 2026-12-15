import InvariantMPTBalance
import Arithmetic

/-! Bounds, encoding, and definedness of signed arithmetic for the public
    MPT balance visitor, including both phases of each callback. -/
namespace XRPL.MPTArithmetic
open InvariantMPTBalance
open Arithmetic (fits lo hi checkedAdd checkedSub expected expected_some)
open InvariantWords (word exact_word)
open Activation (Rules)

theorem id_high (v : Side) : (makeID v).extractLsb' 160 32 = v.sequence := by
  rw [makeID,BitVec.extractLsb'_append_eq_of_le (by decide)]
  simp

theorem id_low (v : Side) : (makeID v).extractLsb' 0 160 = v.issuer := by
  apply BitVec.eq_of_getElem_eq
  intro i h
  rw [makeID,BitVec.getElem_extractLsb',BitVec.getLsbD_append]
  simp [h,BitVec.getLsbD_eq_getElem h]

theorem id_iff {a b : Side} :
    makeID a = makeID b ↔ a.sequence = b.sequence ∧ a.issuer = b.issuer := by
  constructor
  · intro h
    exact ⟨by rw [← id_high a,← id_high b,h],by rw [← id_low a,← id_low b,h]⟩
  · rintro ⟨h,g⟩
    rw [makeID,makeID,h,g]

theorem signed_unsigned (v : Side) :
    BitVec.ofInt 64 (ceiling v).toInt = ceiling v := BitVec.ofInt_toInt

theorem signed (v : Word) (h : v.toNat ≤ cap) : v.toInt = v.toNat := by
  apply BitVec.toInt_eq_toNat_of_lt
  unfold cap at h
  omega

theorem holder_sum (v : Side) (h : guardAmount v = true) :
    (v.amount + v.locked.getD 0).toNat = amount v ∧
    (v.amount + v.locked.getD 0).toInt = amount v ∧ fits (amount v) := by
  have he := (guard_iff v).mp h
  have n : (v.amount + v.locked.getD 0).toNat = amount v := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt he (by decide))
  refine ⟨n,(signed _ (n ▸ he)).trans (by rw [n]),?_⟩
  unfold cap at he
  unfold fits hi lo
  omega

theorem issuance_sum (i : Item) (good : Legal i) (isIssue : i.issuance = true) :
    i.side.outstanding.toInt = i.side.outstanding.toNat ∧
    fits i.side.outstanding.toNat := by
  simp only [Legal,isIssue,if_true] at good
  refine ⟨signed _ good.1,?_⟩
  unfold cap at good
  unfold fits hi lo
  omega

def increment (k : ID) (i : Item) := contribution k true i - contribution k false i

def operation (k : ID) (s : Int) (i : Item) : Option Int :=
  if i.id == k && !i.issuance then
    let n := (i.side.amount + i.side.locked.getD 0).toInt
    if i.terminal then checkedAdd s n else checkedSub s n
  else some s

theorem operation_eq {i : Item} {s : Int} (good : Legal i) (init : fits s) (k : ID) :
    operation k s i = expected (s + increment k i) := by
  by_cases a : i.id = k
  · cases b : i.issuance
    · have exactValue := (holder_sum i.side ((guard_iff _).mpr (by simpa [Legal,b] using good))).2.1
      cases c : i.terminal <;>
        simp [operation,increment,contribution,a,b,c,exactValue,-BitVec.toInt_add,
          Arithmetic.checkedAdd_exact init,Arithmetic.checkedSub_exact init,Int.sub_eq_add_neg] <;> erw [exactValue]
    · simp [operation,increment,contribution,b,expected,init] <;> exact init
  · simp [operation,increment,contribution,a,expected,init] <;> exact init

/-- The outer option indicates whether every executed signed operation
    fits. The inner option is absent after the visitor flags bad input. -/
def checked (k : ID) (s : Int) : List Item → Option (Option Int)
  | [] => some (some s)
  | i :: xs =>
    if valid i then (operation k s i).bind (fun n => checked k n xs)
    else some none

def Safe (k : ID) (s : Int) (xs : List Item) : Prop :=
  ∀ first rest, xs = first ++ rest → (∀ i ∈ first, Legal i) → fits (s + net k first)

def Defined (xs : List Item) : Prop := ∀ k, Safe k 0 xs

variable {xs ys : List Item} {k : ID} {i : Item} {s : Int}

theorem initial (h : Safe k s xs) : fits s := by
  simpa [net,total] using h [] xs rfl (by simp)

theorem net_nil (id : ID) : net id [] = 0 := by simp [net,total]

theorem safe_cons (h : fits s) :
    Safe k s (i :: xs) ↔ (Legal i → Safe k (s + increment k i) xs) := by
  constructor
  · intro safe legal first rest eq all
    have goal := safe (i::first) rest (by rw [eq]; rfl)
      (by simp only [List.forall_mem_cons]; exact ⟨legal,all⟩)
    rw [net_cons,← Int.add_assoc] at goal
    exact goal
  · intro safe first rest eq all
    cases first with
    | nil => simpa [net_nil] using h
    | cons j first =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      rw [List.forall_mem_cons] at all
      rw [net_cons,← Int.add_assoc]
      exact safe all.1 first rest e all.2

theorem defined_iff (init : fits s) :
    (checked k s xs).isSome = true ↔ Safe k s xs := by
  induction xs generalizing s with
  | nil =>
    simp only [checked,Option.isSome_some,true_iff]
    intro first rest eq _
    rw [(List.append_eq_nil_iff.mp eq.symm).1,net_nil,Int.add_zero]
    exact init
  | cons i xs ih =>
    rw [safe_cons init,checked]
    by_cases legal : Legal i
    · rw [if_pos ((valid_iff i).mpr legal),operation_eq legal init,imp_iff_right legal,expected]
      split
      · next h => exact ih h
      · next h =>
        simp only [Option.bind,Option.isSome_none,Bool.false_eq_true,false_iff]
        exact fun safe => h (initial safe)
    · rw [if_neg (mt (valid_iff i).mp legal)]
      simp [legal]

theorem checked_eq (h : Safe k s xs) :
    checked k s xs = some (if xs.all valid then some (s + net k xs) else none) := by
  induction xs generalizing s with
  | nil => simp [checked,net_nil]
  | cons i xs ih =>
    have init := initial h
    rw [checked,List.all_cons]
    by_cases legal : Legal i
    · have rest := (safe_cons init).mp h legal
      rw [(valid_iff i).mpr legal,operation_eq legal init,(expected_some.mpr ⟨initial rest,rfl⟩)]
      simp only [if_true,Bool.true_and,Option.bind]
      rw [ih rest,net_cons,← Int.add_assoc]; rfl
    · have bad : valid i = false := Bool.eq_false_iff.mpr (mt (valid_iff i).mp legal)
      simp [bad]

theorem total_nonnegative (k : ID) (t : Bool) (xs : List Item) : 0 ≤ total k t xs := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [total_cons,contribution]
    split <;> omega

theorem total_append (k : ID) (t : Bool) (xs ys : List Item) :
    total k t (xs ++ ys) = total k t xs + total k t ys := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => rw [List.cons_append,total_cons,total_cons,ih,Int.add_assoc]

theorem totals_bound (first rest : List Item) (k : ID) :
    -total k false (first ++ rest) ≤ net k first ∧
    net k first ≤ total k true (first ++ rest) := by
  rw [total_append,total_append,net]
  have := total_nonnegative k true first
  have := total_nonnegative k true rest
  have := total_nonnegative k false first
  have := total_nonnegative k false rest
  omega

theorem sufficient (h : ∀ id t, total id t xs ≤ (cap : Int)) : Defined xs := by
  intro id first rest eq _
  have bound := totals_bound first rest id
  rw [← eq] at bound
  have a := h id false
  have b := h id true
  unfold cap at a b
  unfold fits hi lo
  omega

theorem signed_prefixes (h : Defined xs) (legal : ∀ i ∈ xs, Legal i)
    (first rest : List Item) (eq : xs = first ++ rest) (id : ID) : fits (net id first) := by
  simpa using h id first rest eq
    (fun i m => legal i (by rw [eq]; exact List.mem_append_left _ m))

/-- The test against the negative bound uses negative signed maximum,
    which differs by one from the minimum signed machine integer. -/
def overflowBits (d : Data) : Bool :=
  let a := word d.prior
  let x := word d.change
  (BitVec.slt 0 x && BitVec.slt (top - x) a) ||
    (BitVec.slt x 0 && BitVec.slt a (-top - x))

def allowsBits (rc : Int) (d : Data) : Bool :=
  !overflowBits d && word d.final == word d.prior + word d.change &&
    !(rc != 0 && word d.change != 0)

def Fits (d : Data) : Prop :=
  0 ≤ d.prior ∧ d.prior ≤ hi ∧ 0 ≤ d.final ∧ d.final ≤ hi ∧ fits d.change

variable {d : Data} {rc : Int} {r : Rules} {tx : Nat} {rs : List Row}

theorem exact (v : Int) (h : fits v) : (word v).toInt = v := by
  apply exact_word
  unfold InvariantWords.fits
  unfold fits hi lo at h
  omega

theorem fits_prior (h : Fits d) : fits d.prior := by unfold Fits fits lo at *; omega
theorem fits_final (h : Fits d) : fits d.final := by unfold Fits fits lo at *; omega

theorem subtract (u v : Int) (h : fits (u - v)) :
    (word u - word v).toInt = u - v := by
  rw [InvariantWords.difference,exact _ h]

theorem thresholds (h : fits s) :
    (0 < s → fits (hi - s)) ∧ (s < 0 → fits (-hi - s)) := by
  unfold fits hi lo at *
  omega

theorem overflow_eq (h : Fits d) : overflowBits d = addOverflows d := by
  have f := h.2.2.2.2
  have pos : (0#64).slt (word d.change) = decide (0 < d.change) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.slt_iff_toInt_lt,exact _ f,decide_eq_true_eq]
    simp
  have neg : (word d.change).slt (0#64) = decide (d.change < 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.slt_iff_toInt_lt,exact _ f,decide_eq_true_eq]
    simp
  have hiWord : top = word hi := by decide
  have loWord : -top = word (-hi) := by decide
  have left : ((0#64).slt (word d.change) && (top - word d.change).slt (word d.prior)) =
      (decide (0 < d.change) && decide (hi - d.change < d.prior)) := by
    rw [pos]
    by_cases sign : 0 < d.change
    · rw [decide_eq_true sign,Bool.true_and,Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [BitVec.slt_iff_toInt_lt,hiWord,subtract _ _ ((thresholds f).1 sign),
        exact _ (fits_prior h),decide_eq_true_eq]
    · simp [sign]
  have right : ((word d.change).slt (0#64) && (word d.prior).slt (-top - word d.change)) =
      (decide (d.change < 0) && decide (d.prior < -hi - d.change)) := by
    rw [neg]
    by_cases sign : d.change < 0
    · rw [decide_eq_true sign,Bool.true_and,Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [BitVec.slt_iff_toInt_lt,loWord,subtract _ _ ((thresholds f).2 sign),
        exact _ (fits_prior h),decide_eq_true_eq]
    · simp [sign]
  unfold overflowBits
  dsimp only
  erw [left,right]; rfl

theorem word_equal {a b : Int} (ha : fits a) (hb : fits b) :
    (word a == word b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  exact ⟨fun h => by rw [← exact a ha,h,exact b hb],congrArg word⟩

theorem allows_eq (h : Fits d) : allowsBits rc d = allows rc d := by
  rw [allowsBits,allows,overflow_eq h]
  cases g : addOverflows d
  · have range := (addition d ⟨h.1,h.2.1⟩).mp g
    have fitsSum : fits (d.prior + d.change) := by
      unfold fits hi lo
      unfold cap at range
      omega
    have sumBits : word d.prior + word d.change = word (d.prior + d.change) := by
      unfold word; rw [BitVec.ofInt_add]
    have noChange : (word d.change != 0) = (d.change != 0) :=
      congrArg (!·) (word_equal h.2.2.2.2 (b := 0) (by decide))
    rw [sumBits,word_equal (fits_final h) fitsSum,noChange]
  · rfl

def checkedID (rc : Int) (xs : List Item) (k : ID) : Option Bool := do
  let delta ← checked k 0 xs
  match delta with
  | none => some false
  | some n => some (allowsBits rc ⟨read k false xs,read k true xs,n⟩)

theorem checkedID_eq (h : Safe k 0 xs) :
    checkedID rc xs k = some
      (xs.all valid && allows rc ((collect xs).atID k)) := by
  unfold checkedID
  rw [checked_eq h]
  by_cases all : xs.all valid = true
  · rw [if_pos all,all,Bool.true_and,collected_zero,Int.zero_add]
    have legal : ∀ i ∈ xs, Legal i := by simpa [valid_iff] using all
    have ht : Fits ⟨read k false xs,read k true xs,net k xs⟩ :=
      ⟨(read_range (by simp) k false legal).1,(read_range (by simp) k false legal).2,
       (read_range (by simp) k true legal).1,(read_range (by simp) k true legal).2,
       by simpa using h xs [] (by simp) legal⟩
    exact congrArg some (allows_eq ht)
  · rw [if_neg all,Bool.eq_false_iff.mpr all]; rfl

theorem checkedID_defined :
    (checkedID rc xs k).isSome = true ↔ Safe k 0 xs := by
  rw [← defined_iff (by decide)]
  unfold checkedID
  cases checked k 0 xs with
  | none => rfl
  | some n => cases n <;> rfl

theorem touched_append (s : Cursor) (xs ys : List Item) :
    (collect (xs ++ ys) s).touched = (ys.map Item.id).reverse ++ (collect xs s).touched := by
  rw [collect,List.foldl_append]
  generalize h : List.foldl record s xs = c
  unfold collect
  rw [h]
  clear h
  induction ys generalizing c with
  | nil => simp
  | cons i ys ih =>
    rw [List.foldl_cons,ih]
    simp [record,List.append_assoc]

theorem absent_safe (absent : k ∉ (collect xs).touched) : Safe k 0 xs := by
  intro pre rest eq _
  rw [eq,touched_append] at absent
  have no := (not_or.mp (mt List.mem_append.mpr absent)).2
  have un := (untouched _ no).2
  rw [collected_zero] at un
  have zero : net k pre = 0 := congrArg Data.change un
  rw [zero]; decide

def finiteAudit (rc : Int) (xs : List Item) : Option Bool :=
  let answers := (collect xs).touched.map (checkedID rc xs)
  if answers.all Option.isSome then some (answers.all (· == some true)) else none

theorem safe_iff :
    ((collect xs).touched.map (checkedID rc xs)).all Option.isSome = true ↔ Defined xs := by
  simp only [List.all_eq_true,List.forall_mem_map,checkedID_defined]
  constructor
  · intro h k
    exact if mem : k ∈ (collect xs).touched then h k mem else absent_safe mem
  · exact fun h id _ => h id

theorem finite_defined : (finiteAudit rc xs).isSome = true ↔ Defined xs := by
  unfold finiteAudit; dsimp only
  split
  · next yes => exact iff_of_true rfl (safe_iff.mp yes)
  · next no => exact iff_of_false (by decide) (mt (@safe_iff xs rc).mpr no)

theorem finite_eq (h : Defined xs) : finiteAudit rc xs = some (audit rc xs) := by
  unfold finiteAudit; dsimp only
  rw [if_pos (safe_iff.mpr h),audit,scan,scanned]
  have eq := fun k => checkedID_eq (rc := rc) (h k)
  cases good : xs.all valid
  · have touched : (collect xs).touched ≠ [] := by
      have t := touched_append {} [] xs
      rw [List.nil_append] at t
      rw [t]
      have ne : xs ≠ [] := by intro e; subst xs; contradiction
      simp [ne]
    have existsKey : ∃ k, k ∈ (collect xs).touched := by
      cases v : (collect xs).touched with
      | nil => contradiction
      | cons k _ => exact ⟨k,List.mem_cons_self⟩
    simp [eq,good,existsKey]
  · simp [eq,good,Function.comp_def]

def finite (r : Rules) (tx : Nat) (rc : Int) (rs : List Row) : Option Bool := do
  let ok ← finiteAudit rc (items rs)
  let fix := Activation.enabled r AmendmentTable.fixCleanup3_4_0.id
  if rc == 0 || fix then
    if confidential.contains tx then some true
    else some (if ok then true else !(Activation.enabled r AmendmentTable.featureMPTokensV2.id || fix))
  else some true

theorem equivalent (h : Defined (items rs)) :
    finite r tx rc rs = some (check r tx rc rs) := by
  unfold finite
  rw [finite_eq h]
  simp only [Option.bind,check]
  split
  · split <;> rfl
  · rfl

end XRPL.MPTArithmetic
