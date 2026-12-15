import PoolOfferProduct
import PoolCounter

namespace XRPL.PoolOfferCertified
open PoolSwap PoolSwapFee PoolOffer PoolOfferProduct
open PoolDecimalUp (Modern)
open PoolSwapExact (weight)
open IouAmount (Config)

variable {c : Config} {a b x y : Nat} {o : Offer} {u v : Pair}
  {fixed up : Bool} {f : CeilIn}

theorem changed (p : o.ki ≠ .iou) (q : o.ko ≠ .iou)
    (balance : o.balances = amounts a b) (low : y < b)
    (size : (a+x)*b < 10^digits c.scale) :
    PoolOffer.changed c o (amounts x y) = some (amounts (a+x) (b-y)) := by
  have z := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right (a+x)
    (show 0 < b by omega)) size
  have := Nat.pow_le_pow_right (n := 10) (by decide) (high c.scale)
  have ok : ¬ (a:Int)+x > IouAmount.cap := by unfold IouAmount.cap; omega
  simp [PoolOffer.changed,PoolOffer.sum,PoolOffer.diff,amounts,balance,p,q,integral,ok,
    Int.ofNat_sub (Nat.le_of_lt low)]

theorem reprice (modern : Modern c.scale) (only : o.multi = false)
    (ki : o.ki ≠ .iou) (ko : o.ko ≠ .iou) (p : 0 < a) (q : 0 < b) (i : 0 < x)
    (fee : o.fee ≤ 1000) (size : (a+x)*b < 10^digits c.scale)
    (lim : x*weight o.fee < 10^digits c.scale) (balance : o.balances = amounts a b)
    (hit : limitIn c.scale fixed o v (integral x) up f = some u)
    (used : consume o u = some (true,true)) :
    invariant c o u = some true ∧
    ∃ y, u = amounts x y ∧ y < b ∧
      PoolOffer.changed c o u = some (amounts (a+x) (b-y)) ∧
      IouAmount.lt (PoolOffer.product c (amounts (a+x) (b-y)))
        (PoolOffer.product c o.balances) = false ∧
      a*b ≤ (a+x)*(b-y) ∧ (0 < o.fee → a*b < (a+x)*(b-y)) := by
  obtain ⟨y,rfl,quote⟩ := limit only ko balance hit
  have r := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_add_right a x)) size
  obtain ⟨low,_,ge,gt⟩ := PoolSwapCertified.invariant modern p q i fee r lim ko quote
  have updated := changed ki ko balance low size
  have ord : IouAmount.lt (PoolOffer.product c (amounts (a+x) (b-y)))
      (PoolOffer.product c o.balances) = false := by
    rw [balance]
    exact ordered p q (by omega) (by omega) ge
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (a+x) (Nat.sub_le _ _)) size)
  exact ⟨PoolOfferBounds.stable (consumed.mp used) updated (Int.ofNat_nonneg _) ord,
    y,rfl,low,updated,ord,ge,gt⟩

end XRPL.PoolOfferCertified
