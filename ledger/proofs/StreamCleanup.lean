import StreamBudget
import DirectoryShrink

/-! Raw missing-index cleanup and the ordered lists of offer erasures
    requested on the next step. The permanent set uses ascending key order. -/
namespace XRPL.StreamCleanup
open Stream StreamBudget
open Activation (Rules)
variable {r : Rules} {b : Book} {n limit i : Nat} {t : Tip} {xs : List Tip}

def keep (r : Rules) (b : Book) (t : Tip) : Option Nat :=
  match judge r b t with
  | .skip _ true => some t.index
  | _ => none

def orphan (t : Tip) : Option (Nat × Nat) :=
  if t.entry.isNone then some (t.dir,t.index) else none

def touched (t : Tip) : Option Nat := if t.entry.isSome then some t.index else none

theorem processed (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    let result := walk r b limit n xs
    let gone := prior r b limit n xs
    result.permanent = gone.filterMap (keep r b) ∧
    result.missing = gone.filterMap orphan ∧ result.consumed = gone.filterMap touched := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons t xs ih =>
    have rest := ih (n+1)
    by_cases full : n ≥ limit
    · simp [walk,prior,done,full]
    cases g : judge r b t with
    | fail | accept => simp [walk,prior,done,full,g]
    | skip why perm =>
      obtain ⟨p,m,c⟩ := rest
      cases perm <;> cases h : t.entry <;>
        simp [walk,prior,g,advance,full,p,m,c,keep,orphan,touched,h]

theorem format (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    let s := run r b n limit xs
    let gone := skipped r b n limit xs
    s.permanent = (unique (gone.filterMap (keep r b))).mergeSort ∧
    s.missing = gone.filterMap orphan ∧ s.consumed = gone.filterMap touched := by
  obtain ⟨p,m,c⟩ := processed r b n limit xs
  cases h : valid b <;> simp [run,skipped,h,done,unique,p,m,c]

theorem dedup {is : List Nat} : i ∈ unique is ↔ i ∈ is := by
  induction is with
  | nil => simp [unique]
  | cons a tail ih =>
    by_cases present : a ∈ tail
    · rw [unique,if_pos present,ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ present) id⟩
    · simp [unique,present,ih]

theorem no_repeat (is : List Nat) : (unique is).Nodup := by
  induction is with
  | nil => simp [unique]
  | cons i tail ih => by_cases h : i ∈ tail <;> simp [unique,h,dedup,ih]

theorem sorted (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    let s := run r b n limit xs
    s.permanent.Nodup ∧ s.permanent.Pairwise (· ≤ ·) := by
  dsimp only
  rw [(format r b n limit xs).1]
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (no_repeat _),?_⟩
  simpa using List.sorted_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (by simp;omega) (by simp;omega)
    (unique ((skipped r b n limit xs).filterMap (keep r b)))

theorem forced : i ∈ (run r b n limit xs).permanent ↔
    ∃ t ∈ skipped r b n limit xs, t.index = i ∧ ∃ why, judge r b t = .skip why true := by
  rw [(format r b n limit xs).1,(List.mergeSort_perm _ _).mem_iff,dedup,List.mem_filterMap]
  apply exists_congr
  intro u
  cases h : judge r b u with
  | skip why perm => cases perm <;> simp [keep,h]
  | accept | fail => simp [keep,h]

theorem missing {dir : Nat} :
    (dir,i) ∈ (run r b n limit xs).missing ↔
    ∃ t ∈ skipped r b n limit xs, t.entry = none ∧ t.dir = dir ∧ t.index = i := by
  rw [(format r b n limit xs).2.1,List.mem_filterMap]
  simp [orphan]

theorem consumed : i ∈ (run r b n limit xs).consumed ↔
    ∃ t ∈ skipped r b n limit xs, t.entry.isSome = true ∧ t.index = i := by
  rw [(format r b n limit xs).2.2,List.mem_filterMap]
  simp [touched]

theorem included (h : i ∈ (run r b n limit xs).permanent) :
    i ∈ (run r b n limit xs).consumed := by
  obtain ⟨u,mem,eq,why,kept⟩ := forced.mp h
  refine consumed.mpr ⟨u,mem,?_,eq⟩
  cases g : u.entry <;> simp [judge,g] at kept ⊢

theorem partition (xs : List Tip) :
    (xs.filterMap orphan).length + (xs.filterMap touched).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : a.entry <;> simp [orphan,touched,h] <;> omega

theorem counter (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    let s := run r b n limit xs
    s.counter = n + s.missing.length + s.consumed.length + if s.status = 0 then 0 else 1 := by
  obtain ⟨_,m,c⟩ := format r b n limit xs
  have parts := partition (skipped r b n limit xs)
  dsimp only
  rw [StreamBudget.counter,m,c]
  omega

theorem erase_miss {is : List Nat} (absent : i ∉ is) :
    erase (some is) i = some is := by simp [erase,List.erase_of_not_mem absent]

theorem erase_present {is : List Nat} (hit : i ∈ is) :
    erase (some is) i = some (is.erase i) ∧
    (is.erase i).length+1 = is.length ∧ (is.erase i).Sublist is := by
  refine ⟨rfl,?_,List.erase_sublist⟩
  have pos := List.length_pos_of_mem hit
  rw [List.length_erase_of_mem hit]
  omega

theorem same_content {s : DirectoryChain.State} {p : Nat} (ok : DirectoryChain.Valid s) :
    (erase ((DirectoryChain.read s p).map DirectoryChain.Page.indexes) i).getD [] =
      (DirectoryChain.remove s p i false).1.indexes p := by
  rw [DirectoryShrink.contents,if_pos rfl,← DirectoryChain.retrieve ok]
  cases (DirectoryChain.read s p).map DirectoryChain.Page.indexes <;> rfl

theorem retains_empty (i : Nat) : erase (some [i]) i = some [] := by
  simp [erase]

end XRPL.StreamCleanup
