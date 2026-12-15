import StrandBound

/-! Local strand obligations restricted to cached forward inputs.
Produced amounts are indexed by slot to permit heterogeneous strands. -/
namespace XRPL.Reachable
open Strand StrandPath StrandReverse StrandBound
open BookStep (Amounts)

def Produced (f : Observe) (i : Nat) (a : Amounts) : Prop :=
  ∃ q, q.index = i ∧ q.dir ≠ .valid ∧ failure (f q) = none ∧ (f q).amount = a

def Capped (f : Observe) (q : Request) : Prop :=
  ∃ a, q.prior.amount = some a ∧ Produced f q.index a ∧ q.amount ≤ a.pay

def Trace (f : Observe) (s : State) : Prop :=
  ∀ q ∈ s.trace, q.dir = .forward → Capped f q

structure Local (cfg : Config) (f : Observe) : Prop where
  stored : Coherent f
  reverse : ∀ q, q.dir = .reverse → failure (f q) = none → (f q).amount.get ≤ q.amount
  forward : ∀ q, q.dir = .forward → ∀ a, q.prior.amount = some a →
    Produced f q.index a → q.amount ≤ a.pay → failure (f q) = none → (f q).amount.get ≤ a.get
  retry : ∀ s target,
    let z := invoke f s 0 .reverse target
    z.reason = none → z.amount.get ≠ 0 → z.amount.get ≠ target →
    (Strand.retry cfg f z 0).reason = none → (repeatAt cfg f z 0).amount.pay ≤ z.amount.pay

/-- Cached suffix after the reverse walk. Across limits, the output of
a previous slot may be less than the next slot's reverse input. -/
inductive Tail (f : Observe) (xs : List Cache) : Nat → Nat → Nat → Nat → Prop
  | nil (i b t : Nat) (le : b ≤ t) : Tail f xs i i b t
  | link {i j b t : Nat} {a : Amounts} (entry : read xs i = some a)
      (origin : Produced f i a) (cap : b ≤ a.pay) (rest : Tail f xs (i+1) j a.get t) :
      Tail f xs i j b t

variable {cfg : Config} {f : Observe} {i j k b t p : Nat} {s z : State}
    {xs ys : List Cache} {d : Dir} {a : Amounts}

theorem weaken (c : Contracts cfg f) : Local cfg f :=
  ⟨c.stored,c.reverse,fun q dir a prior _ _ ok => c.forward q a dir prior ok,c.retry⟩

theorem available (h : read s.steps i = some a) (b : Nat) :
    (ask s i .forward b).prior.amount = some a := by
  simp only [StrandPath.read,Option.bind_eq_some] at h
  obtain ⟨c,eq,k⟩ := h
  simp [ask,eq,k]

theorem produces (ordinary : d ≠ .valid) (ok : (invoke f s i d b).reason = none) :
    Produced f i (invoke f s i d b).amount :=
  ⟨ask s i d b,rfl,ordinary,ok,rfl⟩

theorem trace_call (h : Trace f s) (condition : d = .forward → Capped f (ask s i d b)) :
    Trace f (invoke f s i d b) := by
  intro q mem dir
  simp only [invoke,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact h q old dir
  exact condition dir

theorem trace_require (h : Trace f s) (dry mismatch : Failure) (ok : Bool) :
    Trace f (require s dry mismatch ok) := by
  unfold require
  (repeat' split) <;> exact h

theorem range (h : Tail f xs i j b t) : i ≤ j := by induction h <;> omega

theorem lower (h : Tail f xs i j b t) (le : p ≤ b) : Tail f xs i j p t := by
  cases h with
  | nil _ _ _ cap => exact .nil _ _ _ (Nat.le_trans le cap)
  | link cached origin cap rest => exact .link cached origin (Nat.le_trans le cap) rest

theorem replace (h : Tail f xs i j b t)
    (same : ∀ n, i ≤ n → n < j → ys[n]? = xs[n]?) : Tail f ys i j b t := by
  induction h with
  | nil _ _ _ le => exact .nil _ _ _ le
  | @link i j b t a cached origin cap rest ih =>
    have inside := range rest
    refine .link ?_ origin cap (ih (fun n lo hi => same n (by omega) hi))
    rw [StrandPath.read,same i (Nat.le_refl _) (by omega)]
    exact cached

theorem rest (h : Tail f xs i j b t) (lo : i ≤ k) (hi : k < j)
    (eq : read xs k = some a) : Tail f xs (k+1) j a.get t := by
  induction h with
  | nil => omega
  | @link i j b t v cached origin cap tail ih =>
    by_cases e : i = k
    · subst k
      rw [cached] at eq
      cases eq
      exact tail
    exact ih (by omega) hi

theorem last (h : Tail f xs i j b t) (hi : i < j) :
    ∃ a, read xs (j-1) = some a ∧ a.get ≤ t := by
  induction h with
  | nil => omega
  | @link i j b t a cached origin cap tail ih =>
    by_cases next : i+1 < j
    · exact ih next
    have bound := range tail
    have eq : j = i+1 := by omega
    rw [eq,Nat.add_sub_cancel]
    refine ⟨a,cached,?_⟩
    cases tail with
    | nil => assumption
    | link _ _ _ u => have := range u; omega

theorem first (h : Tail f xs i j b t) (inside : i < j) :
    ∃ a, read xs i = some a ∧ Produced f i a ∧ b ≤ a.pay ∧ Tail f xs (i+1) j a.get t := by
  cases h with
  | nil => omega
  | link cached origin cap tail => exact ⟨_,cached,origin,cap,tail⟩

end XRPL.Reachable
