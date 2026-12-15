import RouteDirect

/-! Exact conditions for ordinary trust-line step construction,
    including auth and no-ripple directionality. -/
namespace XRPL.RoutePermissions
open RouteDirect
open StepPolicyCheck (Seen)

variable {c : Context} {f : Facts} {s : Seen} {p : Nat}

def LineOK (c : Context) (f : Facts) (l : Line) :=
  (f.requireAuth = true → l.zero = true → side c.src c.dst l.auth = true) ∧
  ((priorBook c).isSome = true → side c.src c.dst l.ripple = false) ∧
  (l.owed ≤ 0 → -l.owed < l.limit)

def Ready (c : Context) (f : Facts) (s : Seen) :=
  c.src ≠ 0 ∧ c.dst ≠ 0 ∧ c.src ≠ c.dst ∧ f.existsSrc = true ∧
  freeze c f = 0 ∧ ripple c f = 0 ∧
  (start c ∈ s.books → c.before ≠ [] ∧ ∀ a, priorBook c = some a → a = start c)

theorem liquid : payment c f = 0 ↔ ∃ l, f.line = some l ∧ LineOK c f l := by
  cases eq : f.line with
  | none => simp [payment,eq]
  | some l =>
    cases f1 : f.requireAuth <;> cases z : l.zero <;>
      cases a : side c.src c.dst l.auth <;>
      simp [payment,eq,f1,z,a,LineOK] <;> (repeat' split) <;> simp_all <;> omega

theorem adjacent (eq : previous c = some p) : ripple c f = 0 ↔
    ∃ a b, f.incoming = some a ∧ f.line = some b ∧
      (side c.src p a = false ∨ side c.src c.dst b.ripple = false) := by
  cases h : f.incoming <;> cases e : f.line <;> simp [ripple,h,e,eq]
  next a b => cases i : side c.src p a <;> simp [i]

theorem pure (first : c.before = []) (last : c.last = true) : freeze c f = 0 := by
  simp [freeze,first,last]

theorem shared (outside : c.before ≠ [] ∨ c.last = false) : freeze c f = 0 ↔
    XrpEndpoint.checkFreeze c.src c.dst f.freeze = 0 ∧ f.transfer = 0 := by
  have ne : (c.last && c.before.isEmpty) = false := by
    rcases outside with h|h <;> simp [h]
  simp only [freeze,ne,Bool.false_eq_true,if_false]
  split <;> simp_all

theorem early_ok : early c f s = 0 ↔ Ready c f s := by
  have test : (priorBook c).any (· != start c) = false ↔
      ∀ a, priorBook c = some a → a = start c := by cases h : priorBook c <;> simp
  rw [Ready,← test,early]
  clear test
  (repeat' split) <;> simp_all
  · intro a b d; omega
  · next h => intro ne;exact h.2.resolve_left ne

theorem ok : (check c f s).1 = 0 ↔ Ready c f s ∧
    start c ∉ s.direct0 ∧ finish c ∉ s.direct1 ∧ auth c f = 0 ∧
      (c.crossing = false → ∃ l, f.line = some l ∧ LineOK c f l) := by
  rw [accepts,early_ok,liquid]

theorem reserve (ok : early c f s = 0) (new : start c ∉ s.direct0) (old : finish c ∈ s.direct1) :
    check c f s = (-290,{s with direct0 := start c :: s.direct0}) := by simp [check,ok,new,old]

end XRPL.RoutePermissions
