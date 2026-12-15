import MptEndpoint

/-! Maximal whole-unit delivery and the two checked products in fwdImp. -/
namespace XRPL.MptEndpointAmount
open MptEndpoint
open Exchange (parity maxAmount charge deliverable)

variable {c : Context} {f : Facts} {q n k m : Nat} {d : Bool}

theorem positive (rate : one ≤ q) : 0 < (q : Int) :=
  Int.lt_of_lt_of_le (by decide : 0 < parity) (Int.ofNat_le.mpr rate)

theorem lower (rate : one ≤ q) (n : Nat) : (floor n q : Int) = deliverable n q := by
  exact Int.toNat_of_nonneg (Exchange.rate_at_least_parity (Int.ofNat_nonneg n)
    (Int.ofNat_le.mpr rate)).1

theorem upper (q n : Nat) : (ceil n q : Int) = charge n q := by
  exact Int.toNat_of_nonneg (Exchange.ratio_nonnegative true (Int.ofNat_nonneg n)
    (Int.ofNat_nonneg q) (by decide : 0 < parity))

theorem fee (rate : one ≤ q) : ceil m q ≤ n ↔ m ≤ floor n q := by
  rw [← Int.ofNat_le,← Int.ofNat_le (m:=m),upper,lower rate,Exchange.within_budget _ _ (positive rate)]

theorem floor_le (rate : one ≤ q) (n : Nat) : floor n q ≤ n := by
  rw [← Int.ofNat_le,lower rate]
  exact (Exchange.rate_at_least_parity (Int.ofNat_nonneg n) (Int.ofNat_le.mpr rate)).2

theorem replay (rate : one ≤ q) (n : Nat) : floor (ceil n q) q = n := by
  apply Int.ofNat_inj.mp
  rw [lower rate,upper,Exchange.reverse_forward _ (Int.ofNat_le.mpr rate)]

theorem monotone (rate : one ≤ q) (le : m ≤ n) : ceil m q ≤ ceil n q := by
  rw [fee rate,replay rate];exact le

theorem maximum (rate : one ≤ q) :
    ceil (floor n q) q ≤ n ∧ n < ceil (floor n q + 1) q := by
  rw [fee rate,← Nat.not_le,fee rate]
  omega

theorem checked (rate : one ≤ q) (fit : n ≤ ceiling) :
    Exchange.mulRatio n parity q false = .convert (floor n q) := by
  rw [lower rate]
  exact Exchange.forward_fits (Int.ofNat_nonneg n) (Int.ofNat_le.mpr fit) (Int.ofNat_le.mpr rate)

theorem fee_checked (fit : ceil n q ≤ ceiling) :
    Exchange.mulRatio n q parity true = .convert (ceil n q) := by
  have h : charge n q ≤ maxAmount := by rw [← upper];exact Int.ofNat_le.mpr fit
  rw [upper,Exchange.mulRatio,if_neg (by decide : parity ≠ 0)]
  exact if_neg (Int.not_lt.mpr h)

theorem rate_bound (ok : one ≤ f.rate) (c : Context) (forward : Bool) :
    one ≤ rate c f forward := by
  unfold rate quality
  (repeat' split) <;> omega

theorem minimum (a b : Nat) : ((min a b : Nat) : Int) = min (a : Int) b := by omega

theorem exact_limit (rateOk : one ≤ rate c f false) (liquid : 0 < (maxFlow c f).1) (n : Nat) :
    (limit c f n : Int) = Exchange.reverseAmount n (maxFlow c f).1 (rate c f false) := by
  rw [MptEndpoint.limit,minimum,minimum,lower rateOk,
    Int.toNat_of_nonneg (Int.le_of_lt liquid)]
  exact (Int.min_assoc _ _ _).symm

theorem optimal (rateOk : one ≤ rate c f false) :
    k ≤ limit c f n ↔ k ≤ n ∧ k ≤ (maxFlow c f).1.toNat ∧ ceil k (rate c f false) ≤ ceiling := by
  rw [MptEndpoint.limit,fee rateOk]
  omega

theorem fits (rateOk : one ≤ rate c f false) (n : Nat) :
    limit c f n ≤ n ∧ limit c f n ≤ (maxFlow c f).1.toNat ∧
    ceil (limit c f n) (rate c f false) ≤ ceiling := (optimal rateOk).mp (Nat.le_refl _)

theorem no_limit (rateOk : one ≤ q) (fit : n ≤ ceiling) (enough : floor n q ≤ k) :
    quote k n q d = some ⟨n,floor n q,floor n q,d⟩ := by
  have upper := Nat.le_trans (floor_le rateOk n) fit
  rw [quote,if_neg (Nat.not_lt.mpr upper),if_pos enough]

theorem limiting (rateOk : one ≤ q) (fit : n ≤ ceiling) (less : k < floor n q) :
    quote k n q d = some ⟨ceil k q,k,k,d⟩ ∧ ceil k q ≤ n := by
  have upper := Nat.le_trans (floor_le rateOk n) fit
  have cost := (fee rateOk).mpr (Nat.le_of_lt less)
  exact ⟨by rw [quote,if_neg (Nat.not_lt.mpr upper),if_neg (Nat.not_le.mpr less),
    if_neg (Nat.not_lt.mpr (Nat.le_trans cost fit))],cost⟩

theorem safe (rateOk : one ≤ q) (fit : n ≤ ceiling) (k : Nat) (d : Bool) :
    ∃ z, quote k n q d = some z ∧ z.pay ≤ n ∧ z.get = z.moved ∧
      z.get = min k (floor n q) ∧ z.redeems = d ∧ floor z.pay q = z.get := by
  by_cases enough : floor n q ≤ k
  · exact ⟨_,no_limit rateOk fit enough,Nat.le_refl _,rfl,(Nat.min_eq_right enough).symm,rfl,rfl⟩
  have lt := Nat.lt_of_not_ge enough
  obtain ⟨eq,bound⟩ := limiting (d:=d) rateOk fit lt
  exact ⟨_,eq,bound,rfl,(Nat.min_eq_left (Nat.le_of_lt lt)).symm,rfl,replay rateOk k⟩

end XRPL.MptEndpointAmount
