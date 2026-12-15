import LegacyMptQuote

namespace XRPL.LegacyMptResult
open LegacyMpt LegacyMptQuote
open MptEndpoint (one ceiling ceil floor)

variable {g : Gates} {x : Request} {f : Facts} {n : Nat}

theorem attempted_iff : (run g x f).attempted = some n ↔ gate x f = 0 ∧ quote g x f = .deliver n := by
  by_cases h : gate x f = 0
  · cases q : quote g x f <;> simp [run,q,h,finish,stop] <;> split <;> simp
  · simp [run,h,stop]

theorem attempted_eq (p : (run g x f).attempted = some n) :
    run g x f = finish g x n (f.send n) := by
  have ⟨a,b⟩ := attempted_iff.mp p
  simp [run,a,b]

theorem applied_iff : (run g x f).applied = true ↔ gate x f = 0 ∧
    ∃ n, quote g x f = .deliver n ∧ f.send n = 0 := by
  by_cases h : gate x f = 0
  · cases q : quote g x f <;> simp [run,h,q,finish,stop] <;> split <;> simp_all
  · simp [run,h,stop]

theorem code_iff : (run g x f).applied = true ↔
    (run g x f).threw = false ∧ (run g x f).code = 0 := by
  by_cases h : gate x f = 0
  · cases q : quote g x f <;> simp [run,h,q,finish,stop]
    repeat' split
    all_goals simp_all
  · simp [run,h,stop]

theorem delivered_iff : (run g x f).delivered = some n ↔
    (run g x f).applied = true ∧ g.delivered = true ∧ (run g x f).attempted = some n ∧ n ≠ x.want := by
  by_cases h : gate x f = 0
  · cases q : quote g x f <;> simp [run,h,q,finish,stop]
    repeat' split
    all_goals simp_all <;> omega
  · simp [run,h,stop]

theorem charged_iff (p : (run g x f).attempted = some n) :
    (run g x f).code = 101 ↔ f.send n = 101 ∨ f.send n = 128 ∨ f.send n = 159 := by
  rw [attempted_eq p]
  unfold finish
  repeat' split
  all_goals dsimp; omega

theorem throws_iff : (run g x f).threw = true ↔
    gate x f = 0 ∧ g.cleanup = false ∧
    (f.oldCost = none ∨ (x.allowPartial = true ∧
      (∃ k, f.oldCost = some k ∧ x.budget < k) ∧ f.oldDelivery = none)) := by
  have eq : (run g x f).threw = true ↔ gate x f = 0 ∧ quote g x f = .exception := by
    by_cases h : gate x f = 0
    · cases q : quote g x f <;> simp [run,h,q,finish,stop] <;> split <;> simp
    · simp [run,h,stop]
  rw [eq]
  cases h : g.cleanup
  · simp only [old_exception h,true_and]
  · simp [fixed_noexcept h]

theorem retired (h : g.cleanup = true) (x : Request) (f : Facts) :
    (run g x f).threw = false ∧ ((run g x f).code = 0 ↔ (run g x f).applied = true) := by
  have z : (run g x f).threw = false := by rw [←Bool.not_eq_true,throws_iff]; simp [h]
  simp [z,code_iff]

theorem fixed_optimal (fix : g.cleanup = true) (p : one ≤ rate x f)
    (b : x.budget ≤ ceiling) (w : 0 < x.want) (ok : (run g x f).attempted = some n) :
    0 < n ∧ n ≤ x.want ∧ ceil n (rate x f) ≤ x.budget ∧
    (∀ k, x.minimum = some k → k ≤ n) ∧ (n < x.want → x.allowPartial = true) ∧
    (∀ k, k ≤ x.want → ceil k (rate x f) ≤ x.budget → k ≤ n) := by
  have a := (accepted fix p b w).mp (attempted_iff.mp ok).2
  have v := (best_iff p).mp (Nat.le_of_eq a.1)
  exact ⟨a.2.1,v.1,v.2,a.2.2.2,fun t => by
    cases h : x.allowPartial
    · have := a.2.2.1 h; omega
    · rfl,fun k l m => a.1.symm ▸ (best_iff p).mpr ⟨l,m⟩⟩

theorem fee_checked (fix : g.cleanup = true) (p : one ≤ rate x f)
    (b : x.budget ≤ ceiling) (w : 0 < x.want) (ok : (run g x f).attempted = some n) :
    Exchange.mulRatio n (rate x f) Exchange.parity true = .convert (ceil n (rate x f)) ∧
      Exchange.mulRatio x.budget Exchange.parity (rate x f) false = .convert (floor x.budget (rate x f)) :=
  ⟨MptEndpointAmount.fee_checked (Nat.le_trans (fixed_optimal fix p b w ok).2.2.1 b),
    MptEndpointAmount.checked p b⟩

theorem main (fix : g.cleanup = true) (p : one ≤ rate x f)
    (b : x.budget ≤ ceiling) (w : 0 < x.want) :
    let a := best x (rate x f)
    (run g x f).code = 0 ↔ gate x f = 0 ∧ 0 < a ∧
      (x.allowPartial = false → a = x.want) ∧ enough x a = true ∧ f.send a = 0 := by
  rw [(retired fix x f).2,applied_iff]
  simp only [accepted fix p b w, ←minimum_iff]
  constructor
  · rintro ⟨ok,n,⟨rfl,low,pa,mi⟩,sent⟩
    exact ⟨ok,low,pa,mi,sent⟩
  · rintro ⟨ok,low,pa,mi,sent⟩
    exact ⟨ok,_,⟨rfl,low,pa,mi⟩,sent⟩

end XRPL.LegacyMptResult
