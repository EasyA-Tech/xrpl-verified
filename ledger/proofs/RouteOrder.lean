import RouteResult

/-! Distinct strands are indexed once in the order of first success. -/
namespace XRPL.RouteOrder
open RouteBuild RouteSelect RouteResult
open FlowInterface (Query)
variable {q : Query} {make : Make} {x : Single} {xs ys : List Single}
  {a : List Step} {acc : List (List Step)}

theorem stable (acc : List (List Step)) (xs ys : List Single) :
    kept acc (xs ++ ys) = kept (kept acc xs) ys := by simp [kept]

theorem starts (acc : List (List Step)) (xs : List Single) :
    ∃ suffix, kept acc xs = acc ++ suffix := by
  induction xs generalizing acc with
  | nil => exact ⟨[],by simp [kept]⟩
  | cons x xs ih =>
    by_cases ok : x.code = 0
    · rw [show kept acc (x::xs) = kept (keep acc x.steps) xs by simp [kept,take,ok]]
      rw [keep]
      split
      · exact ih acc
      obtain ⟨t,h⟩ := ih (acc ++ [x.steps])
      exact ⟨x.steps::t,by simp [h]⟩
    rw [show kept acc (x::xs) = kept acc xs by simp [kept,take,ok]]
    exact ih acc

theorem fresh (h : acc.Nodup) (xs : List Single) : (kept acc xs).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    by_cases ok : x.code = 0
    · rw [show kept acc (x::xs) = kept (keep acc x.steps) xs by simp [kept,take,ok]]
      apply ih
      rw [keep]
      split
      · exact h
      next ne =>
        apply List.pairwise_append.mpr
        refine ⟨h,by simp,?_⟩
        intro a ha b hb
        obtain rfl := List.mem_singleton.mp hb
        exact fun e => ne (e ▸ ha)
    rw [show kept acc (x::xs) = kept acc xs by simp [kept,take,ok]]
    exact ih h

theorem nodup (q : Query) (make : Make) : (run q make).strands.Nodup := by
  by_cases h : (run q make).code = 0
  · rw [RouteResult.accepted h]
    exact fresh .nil _
  rw [failed h];simp

theorem first (success : (run q make).code = 0) (dec : evaluated q make = xs ++ x::ys)
    (ok : x.code = 0) (notYet : ∀ y ∈ xs, y.code = 0 → y.steps ≠ x.steps) :
    (run q make).strands[(kept [] xs).length]? = some x.steps := by
  have ne : x.steps ∉ kept [] xs := by
    intro h
    obtain ⟨y,m,z,e⟩ := (members.mp h).resolve_left (by simp)
    exact notYet y m z e
  rw [RouteResult.accepted success,dec,stable]
  have h : kept (kept [] xs) (x::ys) = kept (kept [] xs ++ [x.steps]) ys := by
    simp [kept,take,ok,keep] at ne ⊢
    rw [if_neg ne]
  obtain ⟨t,e⟩ := starts (kept [] xs ++ [x.steps]) ys
  rw [h,e,List.append_assoc,List.getElem?_append_right (by omega)]
  simp

theorem bound (xs : List Single) (acc : List (List Step)) :
    (kept acc xs).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [kept]
  | cons x xs ih =>
    by_cases ok : x.code = 0
    · rw [show kept acc (x::xs) = kept (keep acc x.steps) xs by simp [kept,take,ok]]
      apply Nat.le_trans (ih _)
      rw [keep]
      split <;> simp <;> omega
    rw [show kept acc (x::xs) = kept acc xs by simp [kept,take,ok]]
    exact Nat.le.step (ih acc)

theorem size (q : Query) (make : Make) : (run q make).strands.length ≤ q.paths.length + 1 := by
  by_cases h : (run q make).code = 0
  · rw [RouteResult.accepted h]
    apply Nat.le_trans (bound ..)
    cases eq : q.defaultPath <;> simp [evaluated,paths,eq]
  simp [failed h]

end XRPL.RouteOrder
