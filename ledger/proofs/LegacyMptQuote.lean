import LegacyMpt

namespace XRPL.LegacyMptQuote
open LegacyMpt
open MptEndpoint (one ceiling ceil floor)
open MptEndpointAmount (upper lower fee floor_le maximum)

variable {g : Gates} {x : Request} {f : Facts} {n q : Nat}

theorem gate_iff : gate x f = 0 ↔
    f.sourceAuth = 0 ∧ f.destinationAuth = 0 ∧ f.transfer = 0 ∧ f.deposit = 0 ∧
      (holders x = true → f.frozen = false) := by
  unfold gate
  repeat' split
  all_goals simp_all

theorem rate_lower (p : one ≤ f.rate) (x : Request) : one ≤ rate x f := by
  unfold rate; split <;> omega

theorem minimum_iff : enough x n = true ↔ ∀ k, x.minimum = some k → k ≤ n := by
  cases h : x.minimum <;> simp [enough,h]

theorem required_checked (n q : Nat) :
    match required n q with
    | none => Exchange.mulRatio n q Exchange.parity true = .overflow
    | some k => Exchange.mulRatio n q Exchange.parity true = .convert k := by
  by_cases h : ceiling < ceil n q
  · rw [required,if_pos h]
    have a : Exchange.maxAmount < Exchange.charge n q := by rw [←upper]; exact Int.ofNat_lt.mpr h
    change Exchange.mulRatio n q Exchange.parity true = .overflow
    rw [Exchange.mulRatio,if_neg (by decide : Exchange.parity ≠ 0)]
    exact if_pos a
  · rw [required,if_neg h]
    exact MptEndpointAmount.fee_checked (Nat.le_of_not_gt h)

theorem required_none : required n q = none ↔ ceiling < ceil n q := by simp [required]

theorem fixed_iff (p : one ≤ q) (b : x.budget ≤ ceiling) :
    fixed x q = .deliver n ↔
      (n = x.want ∧ ceil x.want q ≤ x.budget) ∨
      (x.allowPartial = true ∧ n = floor x.budget q ∧ 0 < n ∧ n < x.want) := by
  have limit := fee (m := x.want) (n := x.budget) p
  unfold fixed required
  dsimp
  cases a : x.allowPartial <;> split <;> simp [a] <;>
    repeat' split
  all_goals simp_all <;> omega

def best (x : Request) (q : Nat) := min x.want (floor x.budget q)

theorem best_iff (p : one ≤ q) :
    n ≤ best x q ↔ n ≤ x.want ∧ ceil n q ≤ x.budget := by
  rw [best,fee p]
  omega

theorem optimal (p : one ≤ q) (b : x.budget ≤ ceiling) (w : 0 < x.want) :
    fixed x q = .deliver n ↔ n = best x q ∧ 0 < n ∧
      (x.allowPartial = false → n = x.want) := by
  rw [fixed_iff p b,fee p,best]
  cases x.allowPartial <;> simp <;> omega

theorem fixed_total (x : Request) (q : Nat) : fixed x q ≠ .exception := by
  unfold fixed
  dsimp
  repeat' split
  all_goals simp

theorem fixed_quote (fix : g.cleanup = true) :
    quote g x f = .deliver n ↔ fixed x (rate x f) = .deliver n ∧ enough x n = true := by
  cases h : fixed x (rate x f) <;> simp [quote,fix,h]
  split <;> simp_all
  all_goals intro eq; simp_all

theorem fixed_noexcept (fix : g.cleanup = true) (x : Request) (f : Facts) :
    quote g x f ≠ .exception := by
  have k := fixed_total x (rate x f)
  unfold quote
  rw [if_pos fix]
  split
  · split <;> simp
  · assumption

theorem accepted (fix : g.cleanup = true) (p : one ≤ rate x f) (b : x.budget ≤ ceiling)
    (w : 0 < x.want) :
    quote g x f = .deliver n ↔ n = best x (rate x f) ∧ 0 < n ∧
      (x.allowPartial = false → n = x.want) ∧ (∀ k, x.minimum = some k → k ≤ n) := by
  rw [fixed_quote fix,optimal p b w,minimum_iff,and_assoc,and_assoc]

theorem old_iff :
    old x f = .deliver n ↔ ∃ k, f.oldCost = some k ∧
      ((k ≤ x.budget ∧ n = x.want) ∨
       (x.budget < k ∧ x.allowPartial = true ∧ f.oldDelivery = some n)) := by
  cases h : f.oldCost
  · simp [old,h]
  · rename_i a
    cases hp : x.allowPartial <;> cases hd : f.oldDelivery <;>
      by_cases e : x.budget < a <;> simp [old,h,hp,hd,e] <;> omega

theorem old_exception (h : g.cleanup = false) :
    quote g x f = .exception ↔ f.oldCost = none ∨ (x.allowPartial = true ∧
      (∃ k, f.oldCost = some k ∧ x.budget < k) ∧ f.oldDelivery = none) := by
  cases hc : f.oldCost
  · simp [quote,h,old,hc]
  · rename_i a
    cases hp : x.allowPartial <;> cases hd : f.oldDelivery <;>
      by_cases e : x.budget < a <;> simp [quote,h,old,hp,hc,hd,e] <;> split <;> simp

end XRPL.LegacyMptQuote
