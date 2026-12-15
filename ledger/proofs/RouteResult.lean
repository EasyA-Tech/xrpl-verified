import RouteSelect

/-! Exact set of paths admitted to flow. The first malformed candidate
    takes precedence over all preceding success and failure reports. -/
namespace XRPL.RouteResult
open FlowInterface (Query Element)
open RouteBuild RouteSelect
variable {q : Query} {make : Make} {p : List Element} {a : List Step}
  {xs : List Single} {x : Single}

def paths (q : Query) := if q.defaultPath then []::q.paths else q.paths
def evaluated (q : Query) (make : Make) := (paths q).map (one q make)
def validSet (xs : List Single) :=
  (∀ x ∈ xs, malformed x.code = false) ∧ ∃ x ∈ xs, x.code = 0

theorem ready (q : Query) (make : Make) : Ready (evaluated q make) := by
  intro x h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact single q make p

theorem agrees (q : Query) (make : Make) :
    run q make = collect [] noPaths (evaluated q make) := by
  rw [run,combined]
  · cases e : q.defaultPath <;> simp [evaluated,paths,e]
  have h := ready q make
  cases e : q.defaultPath <;> simp [evaluated,paths,e] at h ⊢ <;> exact h

theorem outcome (q : Query) (make : Make) :
    run q make =
      match (evaluated q make).find? error with
      | some z => reject z.code
      | none =>
        let strands := kept [] (evaluated q make)
        ⟨if strands.isEmpty then lastCode (evaluated q make) noPaths else 0,strands,false⟩ := by
  rw [agrees,describe (ready q make)]
  cases (evaluated q make).find? error <;> rfl

theorem no_throw (q : Query) (make : Make) : (run q make).exception = false := by
  rw [outcome]
  split <;> rfl

theorem some_success : kept [] xs ≠ [] ↔ ∃ x ∈ xs, x.code = 0 := by
  constructor
  · intro ne
    obtain ⟨y,mem⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨x,h,ok,_⟩ := (members.mp mem).resolve_left (by simp)
    exact ⟨x,h,ok⟩
  rintro ⟨x,h,ok⟩ e
  have mem : x.steps ∈ kept [] xs := members.mpr (.inr ⟨x,h,ok,rfl⟩)
  simp [e] at mem

theorem empty_code (empty : kept [] xs = []) : lastCode xs noPaths ≠ 0 := by
  by_cases ne : xs = []
  · rw [ne];decide
  have h := List.getLast_mem ne
  rw [lastCode,List.getLast?_eq_getLast ne]
  intro eq
  exact some_success.mpr ⟨_,h,eq⟩ empty

theorem clean : xs.find? error = none ↔ ∀ x ∈ xs, malformed x.code = false := by
  simp [List.find?_eq_none,error]

theorem malformed_first (bad : (evaluated q make).find? error = some x) :
    run q make = reject x.code ∧ x.code ≠ 0 := by
  rw [outcome,bad]
  refine ⟨rfl,?_⟩
  have h := List.find?_some bad
  intro eq
  simp [error,malformed,eq] at h

theorem success : (run q make).code = 0 ↔ validSet (evaluated q make) := by
  unfold validSet
  rw [← clean,← some_success]
  cases eq : (evaluated q make).find? error with
  | some x =>
    obtain ⟨h,rc⟩ := malformed_first eq
    simp [h,reject,rc]
  | none =>
    rw [outcome,eq]
    by_cases e : kept [] (evaluated q make) = []
    · simp [e,empty_code e]
    simp [e]

theorem accepted (ok : (run q make).code = 0) :
    (run q make).strands = kept [] (evaluated q make) := by
  rw [outcome,clean.mpr (success.mp ok).1]

theorem failed (off : (run q make).code ≠ 0) : (run q make).strands = [] := by
  rw [outcome]
  split
  · rfl
  next h =>
    exact Classical.byContradiction (fun ne =>
      off (success.mpr ⟨clean.mp h,some_success.mp ne⟩))

theorem iff_path : a ∈ (run q make).strands ↔
    (run q make).code = 0 ∧ ∃ p ∈ paths q, one q make p = ⟨0,a⟩ := by
  by_cases ok : (run q make).code = 0
  · rw [accepted ok,members]
    simp [ok,evaluated]
    constructor
    · rintro ⟨x,⟨p,h,rfl⟩,z,g⟩
      exact ⟨p,h,by rw [← z,← g]⟩
    rintro ⟨p,h,eq⟩
    exact ⟨one q make p,⟨p,h,rfl⟩,by rw [eq],by rw [eq]⟩
  simp [failed ok,ok]

theorem chain (hit : a ∈ (run q make).strands) :
    a ≠ [] ∧ (∃ z, RouteChain.follow (RouteChain.beginAt q) a = some z ∧ RouteChain.done q z) ∧
      ∃ p ∈ paths q, RouteMade.Built q make p.isEmpty a ∧ a.length ≤ 2*(p.length+4) := by
  obtain ⟨_,p,member,eq⟩ := iff_path.mp hit
  have ok : (one q make p).code = 0 := by rw [eq]
  obtain ⟨built,positive,size⟩ := RouteMade.accepted ok
  have reach := (RouteChain.checked ok).2.2
  rw [eq] at built positive size reach
  exact ⟨positive,reach,p,member,built,size⟩

end XRPL.RouteResult
