import RouteMade

/-! All candidates are validated. Successes retain first-occurrence
    order. A malformed path aborts even after earlier successes. -/
namespace XRPL.RouteSelect
open RouteBuild
open FlowInterface (Query Element)
variable {q : Query} {make : Make} {p : List Element}
  {x : Single} {xs : List Single} {acc : List (List Step)} {a : List Step}
  {rc : Int} {d : Option Single}

def Good (x : Single) := x.code = 0 → x.steps ≠ []
def Ready (xs : List Single) := ∀ x ∈ xs, Good x
def take (x : Single) : Option (List Step) := if x.code = 0 then some x.steps else none
def kept (acc : List (List Step)) (xs : List Single) := (xs.filterMap take).foldl keep acc
def error (x : Single) := malformed x.code
def lastCode (xs : List Single) (rc : Int) := (xs.getLast?.map Single.code).getD rc

theorem single (q : Query) (make : Make) (p : List Element) : Good (one q make p) :=
  fun h => (RouteMade.accepted h).2.1

theorem keep_mem {b : List Step} : a ∈ keep acc b ↔ a ∈ acc ∨ a = b := by
  rw [keep]
  split
  · next h =>
    exact ⟨.inl,fun z => z.elim id (fun eq => eq.symm ▸ h)⟩
  simp

theorem keep_ne (acc : List (List Step)) (a : List Step) : keep acc a ≠ [] :=
  fun eq => by have h : a ∈ keep acc a := keep_mem.mpr (.inr rfl);simp [eq] at h

theorem ready_cons : Ready (x::xs) ↔ Good x ∧ Ready xs := by simp [Ready]

theorem members : a ∈ kept acc xs ↔ a ∈ acc ∨ ∃ z ∈ xs, z.code = 0 ∧ z.steps = a := by
  induction xs generalizing acc with
  | nil => simp [kept]
  | cons x xs ih =>
    by_cases h : x.code = 0
    · have eq : kept acc (x::xs) = kept (keep acc x.steps) xs := by simp [kept,take,h]
      rw [eq,ih,keep_mem]
      simp [h,or_assoc]
      rw [eq_comm (a:=a) (b:=x.steps)]
    have eq : kept acc (x::xs) = kept acc xs := by simp [kept,take,h]
    rw [eq,ih]
    simp [h]

theorem more (a : List Step) (acc : List (List Step)) (xs : List Single) :
    kept (keep acc a) xs ≠ [] := by
  have h : a ∈ kept (keep acc a) xs := members.mpr (.inl (keep_mem.mpr (.inr rfl)))
  exact fun eq => by simp [eq] at h

theorem describe (h : Ready xs) (acc : List (List Step)) (rc : Int) :
    collect acc rc xs =
      match xs.find? error with
      | some x => reject x.code
      | none =>
        let z := kept acc xs
        ⟨if z.isEmpty then lastCode xs rc else 0,z,false⟩ := by
  induction xs generalizing acc rc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := ready_cons.mp h
    by_cases yes : x.code = 0
    · have ne := ok yes
      have eq : kept acc (x::xs) = kept (keep acc x.steps) xs := by simp [kept,take,yes]
      have safe : error x = false := by simp [error,yes,malformed]
      rw [collect,if_neg (by simp [yes]),if_neg (by simpa using ne),ih rest]
      rw [List.find?_cons,safe,eq]
      cases xs.find? error <;> simp [more]
    have eq : kept acc (x::xs) = kept acc xs := by simp [kept,take,yes]
    have last : lastCode (x::xs) rc = lastCode xs x.code := by
      cases xs with
      | nil => rfl
      | cons y ys => simp [lastCode,List.getLast?_eq_getLast]; rfl
    rw [collect,if_pos yes,List.find?_cons,eq,last]
    cases code : error x
    · rw [if_neg (show malformed x.code ≠ true by exact Bool.eq_false_iff.mp code)]
      exact ih rest acc x.code
    rw [if_pos (show malformed x.code = true from code)]

theorem prior_irrelevant (h : Ready xs) (n : xs ≠ []) (acc : List (List Step)) (rc rc' : Int) :
    collect acc rc xs = collect acc rc' xs := by
  have k : lastCode xs rc = lastCode xs rc' := by
    simp [lastCode,List.getLast?_eq_getLast,n]
  rw [describe h,describe h,k]

theorem combined (h : Ready (d.toList ++ xs)) :
    combine d xs = collect [] noPaths (d.toList ++ xs) := by
  cases d with
  | none =>
    cases xs with
    | nil => rfl
    | cons y ys => exact prior_irrelevant h (by simp) _ _ _
  | some a =>
    change Ready (a::xs) at h
    change combine (some a) xs = collect [] noPaths (a::xs)
    obtain ⟨_,rest⟩ := ready_cons.mp h
    rw [combine,collect]
    by_cases zero : a.code = 0
    · simp only [if_neg (show ¬a.code ≠ 0 from fun h => h zero)]
      split
      · rfl
      simp only [keep,List.not_mem_nil,if_false,List.nil_append]
      have ne : kept [a.steps] xs ≠ [] := more a.steps [] xs
      rw [describe rest,describe rest]
      cases xs.find? error <;> simp [ne]
    rw [if_pos zero,if_pos zero]
    cases test : malformed a.code
    · cases xs with
      | nil => rfl
      | cons y ys => exact prior_irrelevant rest (by simp) _ _ _
    rfl

end XRPL.RouteSelect
