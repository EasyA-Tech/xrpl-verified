import MptEndpointRun

/-! Repeated reverse quotes and forward budgets no larger than the cache input. -/
namespace XRPL.MptEndpointBound
open MptEndpoint MptEndpointCache MptEndpointAmount MptEndpointRun

variable {c : Context} {f g : Facts} {q n k : Nat} {a old : Cache} {d : Bool}

theorem affordable (ok : one ≤ q) (eq : quote k n q d = some a) : a.pay ≤ n := by
  unfold quote at eq
  dsimp only at eq
  split at eq
  · contradiction
  split at eq
  · cases eq;exact Nat.le_refl _
  next no =>
    split at eq
    · contradiction
    cases eq;exact (fee ok).mpr (Nat.le_of_lt (Nat.lt_of_not_ge no))

theorem clamp (bound : n ≤ old.pay) (ok : one ≤ f.rate) (c : Context) :
    (forward c f old n).cache.get ≤ old.get := by
  by_cases h : 0 < (maxFlow c f).1
  · cases eq : quote (maxFlow c f).1.toNat n (rate c f true) (maxFlow c f).2 with
    | none =>
      rw [forward]
      dsimp only
      rw [if_neg (Int.not_le.mpr h),eq]
      exact Nat.zero_le _
    | some z =>
      rw [used h eq]
      have le := affordable (rate_bound ok c true) eq
      exact Nat.le_trans (outcome c f (adjust old z f.wide)).2.2.1
        (MptEndpointCache.monotone (Nat.le_trans le bound)).2
  · rw [(empty (Int.not_lt.mp h) old n).2];exact Nat.zero_le _

theorem priced (c : Context) (f : Facts) (n : Nat) :
    let z := (reverse c f n).cache
    z.pay = ceil z.get (rate c f false) := by
  have free : ceil 0 (rate c f false) = 0 := by
    simp [ceil,Exchange.charge,Exchange.up,Exchange.rounded]
  by_cases h : 0 < (maxFlow c f).1
  · by_cases live : Open c f
    · rw [(paid h live n).1];rfl
    · rw [funded h,blocked live];exact free.symm
  · rw [(empty (Int.not_lt.mp h) (clear false) n).1];exact free.symm

theorem retry (ok : one ≤ g.rate) (same : rate c f false = rate c g false) (n : Nat) :
    let z := (reverse c f n).cache
    (reverse c g z.get).cache.pay ≤ z.pay := by
  dsimp only
  rw [priced c g,priced c f,same]
  exact MptEndpointAmount.monotone (rate_bound ok c false)
    (reverse_bound ok c _).2.2.1

theorem first_one (initial : c.previous = false) (f : Facts) (dir : Bool) :
    rate c f dir = one := by
  simp [rate,quality,initial]

theorem first_retry (ok : one ≤ g.rate) (initial : c.previous = false) (n : Nat) :
    let z := (reverse c f n).cache
    (reverse c g z.get).cache.pay ≤ z.pay :=
  retry ok ((first_one initial f false).trans (first_one initial g false).symm) n

end XRPL.MptEndpointBound
