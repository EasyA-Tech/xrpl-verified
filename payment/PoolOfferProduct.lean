import PoolSwapCertified
import PoolOfferBounds

namespace XRPL.PoolOfferProduct
open PoolSwap PoolSwapFee PoolSwapScale
open PoolOffer
open IouAmount (Scale Config Mode floorLog)
open IouAmountFit (floor_bounds)

def amounts (x y : Nat) : Pair := ⟨integral x,integral y⟩

variable {s : Scale} {m : Mode} {a b x y : Nat} {o : Offer} {u : Pair}

theorem monotone (p : 0 < a) (h : a ≤ b) : floorLog a ≤ floorLog b := by
  have low := (floor_bounds p).1
  have high := (floor_bounds (Nat.lt_of_lt_of_le p h)).2
  apply Nat.le_of_not_gt
  intro no
  have := Nat.pow_le_pow_right (n := 10) (by decide)
    (show floorLog b + 1 ≤ floorLog a by omega)
  omega

theorem compare (p : 0 < a) (h : a ≤ b) (r : b < 10^digits s) :
    IouAmount.lt (norm s b 0) (norm s a 0) = false := by
  have q := Nat.lt_of_lt_of_le p h
  have le := monotone p h
  have f := narrow q r
  have hp : 0 < a * 10^(digits s-floorLog a) := Nat.mul_pos p (Nat.pow_pos (by decide))
  have hq : 0 < b * 10^(digits s-floorLog b) := Nat.mul_pos q (Nat.pow_pos (by decide))
  have later : ¬ (0:Int) - (↑(digits s-floorLog b):Int) < 0 - (↑(digits s-floorLog a):Int) := by omega
  simp only [IouAmount.lt,norm,lift,embed,show ∀ n : Nat, ¬ (n:Int) < 0 by intro n; omega,
    Int.ofNat_eq_zero,Nat.ne_of_gt hp,Nat.ne_of_gt hq,decide_false,bne_self_eq_false,
    Bool.false_eq_true,if_false,later]
  split
  · rfl
  · have eq : floorLog a = floorLog b := by omega
    simp only [eq]
    have := Nat.mul_le_mul_right (10^(digits s-floorLog b)) h
    simp only [decide_eq_false_iff_not]; omega

theorem product (p : 0 < a) (q : 0 < b) (r : a*b < 10^digits s) :
    PoolOffer.product ⟨s,m⟩ (amounts a b) = norm s (a*b) 0 :=
  cast_product p q r 0 0 m

theorem ordered (p : 0 < a) (q : 0 < b) (j : 0 < x) (k : 0 < y)
    (g : a*b ≤ x*y) (r : x*y < 10^digits s) :
    IouAmount.lt (PoolOffer.product ⟨s,m⟩ (amounts x y))
      (PoolOffer.product ⟨s,m⟩ (amounts a b)) = false := by
  rw [product j k r,product p q (Nat.lt_of_le_of_lt g r)]
  exact compare (Nat.mul_pos p q) g r

theorem limit {fixed up : Bool} {f : CeilIn} {v : Pair} (only : o.multi = false)
    (kind : o.ko ≠ .iou) (balance : o.balances = amounts a b)
    (hit : limitIn s fixed o v (integral x) up f = some u) :
    ∃ y, u = amounts x y ∧ inUnits s o.ki o.ko a b x o.fee = some y := by
  simp only [limitIn,only,Bool.false_eq_true,if_false,balance,amounts] at hit
  obtain ⟨z,pass,rfl⟩ := Option.map_eq_some.mp hit
  have ok := PoolSwapConvert.in_fits pass
  simp only [PoolSwapConvert.Fits,kind,if_false] at ok
  refine ⟨z.mantissa.toNat,?_,?_⟩
  · simp only [amounts,integral,Int.toNat_of_nonneg ok.1,←ok.2.1]
  · rw [inUnits,pass]; rfl

end XRPL.PoolOfferProduct
