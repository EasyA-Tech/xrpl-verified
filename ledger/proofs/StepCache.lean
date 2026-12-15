import StepLedger

/-! Exact cache correction rule and integral validFwd result. A failed
    checkNear reports the newly computed output. A FlowException returns zero. -/
namespace XRPL.StepCache
open BookStep (Math Amounts Call limitStepOut)
open StepPass
open StepTotal (plus fits valid)

def check (old next : Option Amounts) : Bool × Nat :=
  match old,next with
  | some x,some y => (x.pay == y.pay && x.get == y.get,y.get)
  | _,_ => (false,0)

def result (s : State) := if s.error.isSome then none else some s.total

def recheck (m : Math) (token skip : Bool) (cache : Option Amounts)
    (budget : Nat) (xs : List Item) : Bool × Nat :=
  match cache with
  | none => (false,0)
  | some x => check cache (result (run m ⟨.forward x,budget,token,skip⟩ {} xs))

variable {m : Math} {x cache : Amounts} {token skip : Bool} {a : Item} {p u : Use}
  {left budget : Nat} {xs : List Item} {old next : Option Amounts}

theorem check_iff : (check old next).1 = true ↔ ∃ x, old = some x ∧ next = some x := by
  cases old <;> cases next <;> simp [check]
  next a b => cases a; cases b; simp [eq_comm]

theorem mismatch (off : x ≠ cache) : check (some cache) (some x) = (false,x.get) := by
  have no : (check (some cache) (some x)).1 = false := by
    rw [Bool.eq_false_iff,Ne,check_iff]; simp [off]
  exact Prod.ext no rfl

theorem replay : (recheck m token skip (some cache) budget xs).1 = true ↔
    let z := run m ⟨.forward cache,budget,token,skip⟩ {} xs
    z.error = none ∧ z.total = cache := by
  simp [recheck,check_iff,result]

theorem feasible (cap : fits budget)
    (yes : (recheck m token skip (some cache) budget xs).1 = true) :
    cache.pay ≤ budget ∧ valid cache ∧ (recheck m token skip (some cache) budget xs).2 = cache.get := by
  have h := replay.mp yes
  have b := StepLedger.bounded (m := m)
    (c := ⟨.forward cache,budget,token,skip⟩) cap xs
  have free := h.1
  have eq := h.2
  refine ⟨eq ▸ b.2.2.1,?_,?_⟩
  · exact eq ▸ b.2.1
  simp [recheck,result,free,eq,check]

theorem guard (no : p.corrected = false) (hit : correct m token x cache left a p = .take u) :
    u.corrected = true ↔
      cache.get < x.get + p.adjusted.step.get ∧ x.pay + p.adjusted.step.pay ≤ cache.pay ∧
      x.get ≤ cache.get ∧ ∃ z, limitStepOut m token a.call (cache.get-x.get) = some z ∧
        z.step.pay = left := by
  simp only [correct] at hit
  split at hit
  · contradiction
  split at hit
  · next test =>
    split at hit
    · contradiction
    next ok =>
      have bound := Nat.le_of_not_gt ok
      split at hit
      · contradiction
      next z orig =>
        have l : cache.get < x.get + p.adjusted.step.get := test.1
        have r : x.pay + p.adjusted.step.pay ≤ cache.pay := test.2
        split at hit
        · next eq =>
          cases hit
          exact ⟨fun _ => ⟨l,r,bound,z,orig,eq⟩,fun _ => rfl⟩
        next ne =>
          cases hit
          simp [no,orig,ne]
  next off =>
    cases hit
    change ¬ (cache.get < x.get + p.adjusted.step.get ∧ x.pay + p.adjusted.step.pay ≤ cache.pay) at off
    exact ⟨fun h => (Bool.false_ne_true (no.symm.trans h)).elim,fun h => (off ⟨h.1,h.2.1⟩).elim⟩

end XRPL.StepCache
