import PoolDecimalUp

namespace XRPL.PoolDecimalFit
open IouAmount (Scale Slot fit number drop depth corrected nonempty cap floorLog)
open PoolSwapFee (digits high)
open PoolDecimalDown PoolDecimalUp

variable {s : Scale} {e : Int} {n k : Nat}

theorem keep (q d : Nat) (sticky : Bool) (h : -256 ≤ e) :
    value (q+sticky.toNat) e ≤
    top ⟨q/10^d,e+d,IouAmount.guard (q%10^d) (10^d) sticky⟩ := by
  simp only [top]
  cases g : nonempty (IouAmount.guard (q%10^d) (10^d) sticky)
  · have a := (IouAmountRound.rem_iff (r := q%10^d)
      (show 0 < 10^d from Nat.pow_pos (by decide)) sticky)
    rw [g] at a
    simp at a
    have eq : q/10^d * 10^d = q := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero a.1)
    have w := expand (e := e+d) (q/10^d) d (by omega)
    rw [eq,show e+d-(d:Int) = e by omega] at w
    simp only [a.2,Bool.toNat_false,Nat.add_zero]
    exact Nat.le_of_eq w
  · apply Nat.le_trans _ (next_digit q d h)
    exact Nat.mul_le_mul_right _ (by cases sticky <;> simp)

theorem fitted (s : Scale) (n : Nat) (sticky : Bool) (h : -237 ≤ e) :
    let g := digits s - floorLog n
    value (n*10^g+sticky.toNat) (e-g) ≤ top (fit (digits s) n e sticky) := by
  have := high s
  exact keep (n*10^(digits s - floorLog n)) (floorLog n - digits s) sticky (by omega)

theorem finish (m : Modern s) (p : 0 < n) (h : -237 ≤ e) (sticky : Bool) :
    let a := fit (digits s) n e sticky
    top a ≤ pair (number ⟨s,.up⟩ false n e sticky) := by
  have l := (fit_down n sticky h s).2
  rw [number,if_neg (Nat.ne_of_gt p)]
  dsimp only [digits] at l ⊢
  generalize (if corrected ⟨s,.up⟩ then cap+3 else cap) = bound
  split
  · apply Nat.le_trans (dropped (by omega))
    exact wide_up m (by simp only [drop]; omega)
  · exact wide_up m l

theorem finer (n k g : Nat) (sticky : Bool) (r : g ≤ k) (h : -256 ≤ e-k) :
    value (n*10^k+sticky.toNat) (e-k) ≤ value (n*10^g+sticky.toNat) (e-g) := by
  have w := expand (e := e-g) (n*10^g+sticky.toNat) (k-g) (by omega)
  rw [show e-g-((k-g:Nat):Int) = e-k by omega,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,
      Nat.add_sub_of_le r] at w
  rw [←w]
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) _

theorem number_bound (m : Modern s) (p : 0 < n) (h : -237 ≤ e)
    (r : digits s - floorLog n ≤ k) (l : -256 ≤ e-k) (sticky : Bool) :
    value (n*10^k+sticky.toNat) (e-k) ≤ pair (number ⟨s,.up⟩ false n e sticky) :=
  Nat.le_trans (finer n k _ sticky r l) (Nat.le_trans (fitted s n sticky h)
    (finish m p h sticky))

end XRPL.PoolDecimalFit
