import InvariantSponsor

/-! Signed-64 safety for each sponsorship accumulator. The checked
    interpreter returns none outside the defined arithmetic domain. -/
namespace XRPL.SponsorArithmetic
open InvariantSponsor
open Arithmetic (fits checkedAdd checkedSub expected_some checkedAdd_exact checkedSub_exact)
open Metric

abbrev limit : Int := 4294967295

def checked (m : Metric) (s : Int) : List Row → Option Int
  | [] => some s
  | v :: vs => (checkedAdd s (delta v m)).bind fun t => checked m t vs

def Safe (m : Metric) (s : Int) (rs : List Row) : Prop :=
  ∀ pre post, rs = pre ++ post → fits (s + movement pre m)

def Defined (rs : List Row) : Prop := rs.length < 2^64 ∧ ∀ m, Safe m 0 rs

variable {rs xs ys : List Row} {m : Metric} {s z : Int}

theorem word_range (w : Word) : 0 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ limit := by
  have := w.isLt
  unfold limit
  omega

theorem delta_range (v : Row) (m : Metric) : -limit ≤ delta v m ∧ delta v m ≤ limit := by
  have h₁ := word_range (after v m)
  have h₂ := word_range (before v m)
  unfold delta
  omega

theorem difference (v : Row) (m : Metric) :
    checkedSub (after v m).toNat (before v m).toNat = some (delta v m) := by
  have h := word_range (after v m)
  have d := delta_range v m
  unfold limit at h d
  rw [checkedSub_exact (by unfold fits Arithmetic.lo Arithmetic.hi; omega),expected_some]
  exact ⟨show fits (delta v m) by unfold fits Arithmetic.lo Arithmetic.hi; omega,rfl⟩

theorem presence_int (v : Row) :
    -1 ≤ delta v .presence ∧ delta v .presence ≤ 1 := by
  simp only [delta,after,before,snapshot]
  split <;> split <;> decide

theorem safe_cons (v : Row) :
    Safe m s (v::rs) ↔ fits s ∧ Safe m (s + delta v m) rs := by
  constructor
  · intro h
    refine ⟨by simpa [movement_nil] using h [] (v::rs) rfl,?_⟩
    intro pre post eq
    have hit := h (v::pre) post (by rw [eq,List.cons_append])
    simpa only [movement_cons,Int.add_assoc] using hit
  · rintro ⟨ok,tail⟩ pre post eq
    cases pre with
    | nil => simpa [movement_nil] using ok
    | cons w rest =>
      simp only [List.cons_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,restEq⟩
      simpa only [movement_cons,Int.add_assoc] using tail rest post restEq

theorem safe_start (h : Safe m s rs) : fits s := by
  simpa [movement_nil] using h [] rs rfl

theorem safe_end (h : Safe m s rs) : fits (s + movement rs m) := h rs [] (by simp)

theorem checked_iff (hs : fits s) :
    checked m s rs = some z ↔ Safe m s rs ∧ z = s + movement rs m := by
  induction rs generalizing s with
  | nil =>
    have base : Safe m s [] := by
      intro p q eq
      have empty : p = [] := (List.append_eq_nil_iff.mp eq.symm).1
      simpa [empty,movement_nil] using hs
    simp [checked,base,movement_nil,eq_comm]
  | cons v vs ih =>
    rw [checked,checkedAdd_exact hs,Option.bind_eq_some,safe_cons,movement_cons,← Int.add_assoc]
    constructor
    · rintro ⟨next,hit,tail⟩
      obtain ⟨fit,rfl⟩ := expected_some.mp hit
      obtain ⟨ok,amount⟩ := (ih fit).mp tail
      exact ⟨⟨hs,ok⟩,amount⟩
    · rintro ⟨⟨_,tail⟩,amount⟩
      exact ⟨_,expected_some.mpr ⟨safe_start tail,rfl⟩,
        (ih (safe_start tail)).mpr ⟨tail,amount⟩⟩

theorem bound (rs : List Row) (m : Metric) :
    -limit * rs.length ≤ movement rs m ∧ movement rs m ≤ limit * rs.length := by
  induction rs with
  | nil => simp [movement_nil]
  | cons v vs ih =>
    have single := delta_range v m
    rw [movement_cons,List.length_cons]
    unfold limit at *
    omega

theorem sized (room : rs.length ≤ 2^31) : Defined rs := by
  refine ⟨by omega,?_⟩
  intro kind pre post eq
  have size := room
  rw [eq,List.length_append] at size
  have range := bound pre kind
  unfold limit at range
  unfold fits Arithmetic.lo Arithmetic.hi
  omega

theorem positive_range (side : Row → Metric → Word) (rs : List Row) (m : Metric) :
    0 ≤ total side rs m := by
  induction rs with
  | nil => simp [total]
  | cons v vs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem total_part (side : Row → Metric → Word) (xs ys : List Row) (m : Metric) :
    total side xs m ≤ total side (xs ++ ys) m := by
  induction xs with
  | nil => simpa [total] using positive_range side ys m
  | cons v vs ih =>
    simp only [total,List.map_cons,List.cons_append,List.sum_cons] at *
    omega

theorem totals_small (room : rs.length < 2^64)
    (old : ∀ m, total before rs m ≤ Arithmetic.hi)
    (new : ∀ m, total after rs m ≤ Arithmetic.hi) : Defined rs := by
  refine ⟨room,?_⟩
  intro kind pre post eq
  subst rs
  have high := Int.le_trans (total_part after pre post kind) (new _)
  have low := Int.le_trans (total_part before pre post kind) (old _)
  have l := positive_range before pre kind
  have r := positive_range after pre kind
  unfold Arithmetic.hi at high low
  unfold movement fits Arithmetic.lo Arithmetic.hi
  omega

def increment (n : BitVec 64) (v : Row) : BitVec 64 :=
  n + BitVec.ofNat 64 (below v).toNat

theorem count (rs : List Row) (n : BitVec 64) :
    rs.foldl increment n = n + BitVec.ofNat 64 (rs.filter below).length := by
  induction rs generalizing n with
  | nil => simp
  | cons v vs ih =>
    cases low : below v <;>
      simp [List.foldl_cons,increment,low,ih,BitVec.ofNat_add,BitVec.add_assoc]
    rw [BitVec.add_comm (1#64)]

theorem exact_count (room : rs.length < 2^64) :
    (rs.foldl increment 0).toNat = (scan rs).short := by
  have small := Nat.lt_of_le_of_lt (List.length_filter_le below rs) room
  rw [count,counted]
  simp [Nat.mod_eq_of_lt small]

def finite (rs : List Row) : Option (Bool × Bool) := do
  let a ← checked .sponsored 0 rs
  let b ← checked .sponsoring 0 rs
  let c ← checked .objects 0 rs
  let d ← checked .accounts 0 rs
  let p ← checked .presence 0 rs
  let n := rs.foldl increment 0
  some ((a == b && n == 0 && c == a),d == p)

theorem exact_sum (ok : Defined rs) (m : Metric) :
    checked m 0 rs = some ((scan rs).sums m) :=
  (checked_iff (by decide)).mpr ⟨ok.2 m,by rw [scanned,Int.zero_add]⟩

theorem equivalent (ok : Defined rs) : finite rs = some (owners rs,accounts rs) := by
  have none : rs.foldl increment 0 = 0 ↔ (scan rs).short = 0 := by
    rw [BitVec.toNat_eq,exact_count ok.1]; rfl
  apply Eq.trans (b := some (((scan rs).sums .sponsored == (scan rs).sums .sponsoring &&
     rs.foldl increment 0 == 0 && (scan rs).sums .objects == (scan rs).sums .sponsored),accounts rs))
  · simp [finite,exact_sum ok,InvariantSponsor.accounts]
  · apply congrArg some
    refine Prod.ext ?_ rfl
    apply Bool.eq_iff_iff.mpr
    simp [owners,and_assoc]
    exact fun _ _ => none

end XRPL.SponsorArithmetic
