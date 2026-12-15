import IouAmountSum

namespace XRPL.IouAmountExact
open IouAmount IouAmountFit IouAmountLaw IouAmountScale IouAmountOrder IouAmountSum

variable {x y z : Amount}

theorem before_round (h : Normal z) (n : z.mantissa ≠ 0) (c : Config) (b : Bool) :
    let a := liftAmount c z
    let u := a.mantissa.natAbs
    let s : Slot := ⟨u,a.exponent,⟨0,false⟩⟩
    roundWide c b (if u ≥ 10^(depth c + 1) || u > cap then drop s else s) =
      (u,a.exponent) := by
  let a := liftAmount c z
  let u := a.mantissa.natAbs
  have l : 10^depth c ≤ u := (lifted h n c).1
  have r : u < 10^(depth c + 1) := (lifted h n c).2.1
  dsimp only
  by_cases s : u ≤ cap
  · rw [if_neg (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact not_or.mpr ⟨Nat.not_le.mpr r,Nat.not_lt.mpr s⟩), round_empty _ _ _ s,recover,if_neg (Nat.not_lt.mpr l)]
  have v : depth c = 18 := by
    by_cases w : c.scale = .small
    · simp [depth,w] at r; unfold cap at s; omega
    · simp [depth,w]
  have p : u%10 = 0 := by simp [u,a,liftAmount,v,Int.natAbs_mul]; omega
  rw [v] at l r
  have d : drop ⟨u,a.exponent,⟨0,false⟩⟩ = ⟨u/10,a.exponent+1,⟨0,false⟩⟩ := by simp [drop,push,p]
  rw [if_pos (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Or.inr (Nat.lt_of_not_ge s)),
      d,round_empty b _ (u/10) (by unfold cap; omega),recover,v,if_pos (by omega)]
  congr 1
  · change u / 10 * 10 = u; omega
  · change a.exponent+1-1 = a.exponent; omega

theorem number_same (h : Normal z) (n : z.mantissa ≠ 0) (c : Config) (b : Bool) :
    let a := liftAmount c z
    number c b a.mantissa.natAbs a.exponent false = (a.mantissa.natAbs,a.exponent) := by
  have l := (lifted h n c).1
  have r := (lifted h n c).2.1
  by_cases s : c.scale = .small
  · have v : depth c = 15 := by simp [depth,s]
    rw [v] at l r
    have u : (liftAmount c z).mantissa.natAbs ≤ cap := by unfold cap; omega
    have k : ¬(liftAmount c z).mantissa.natAbs > (if corrected c then cap+3 else cap) := by split <;> omega
    have p : (liftAmount c z).mantissa.natAbs ≠ 0 := by omega
    simp only [number,if_neg p,v,fit_exact l r,if_neg k,round_empty b _ _ u,recover,
      if_neg (Nat.not_lt.mpr l)]
  · have v : depth c = 18 := by simp [depth,s]
    rw [v] at l r
    exact round_divisible b _ l r (by simp [liftAmount,v,Int.natAbs_mul]; omega) v

theorem number_sum (h : Normal z) (n : z.mantissa ≠ 0) (c : Config)
    (e : x.exponent = y.exponent) (f : x.exponent = (liftAmount c z).exponent)
    (s : decide (x.mantissa < 0) = decide (y.mantissa < 0))
    (m : x.mantissa.natAbs + y.mantissa.natAbs = (liftAmount c z).mantissa.natAbs) :
    addNumbers c x y = ((liftAmount c z).mantissa.natAbs,(liftAmount c z).exponent) := by
  unfold addNumbers
  simp only [align_eq e c,s,if_true,m,f]
  split
  · exact number_same h n c _
  · rw [before_round h n c]
    exact number_same h n c _

def sum (x y : Amount) : Amount := ⟨x.mantissa+y.mantissa,x.exponent⟩

theorem exact_sum (h : Normal x) (k : Normal y) (p : 0 < x.mantissa) (q : 0 < y.mantissa)
    (e : x.exponent = y.exponent) (u : x.mantissa + y.mantissa < 10^16) (c : Config) :
    add c x y = .ok (sum x y) := by
  have ax : x.mantissa ≠ 0 := by omega
  have ay : y.mantissa ≠ 0 := by omega
  have nx : x ≠ zero := by intro t; subst x; contradiction
  have ny : y ≠ zero := by intro t; subst y; contradiction
  have nn : x ≠ neg y := by
    intro t
    rw [t,neg,if_neg ay] at p
    dsimp at p; omega
  have l : lt x (neg y) = false := by
    simp [lt,neg,ay,Int.not_lt.mpr (Int.le_of_lt p),q]
  have m := normalized h ax
  have a : Normal (sum x y) := by right; simp only [sum]; omega
  have z : (sum x y).mantissa ≠ 0 := by simp only [sum]; omega
  have f : (liftAmount c x).exponent = (liftAmount c y).exponent := by simp [liftAmount,e]
  have j : decide ((liftAmount c x).mantissa < 0) = decide ((liftAmount c y).mantissa < 0) := by
    rw [(lifted h ax c).2.2.2.2,(lifted k ay c).2.2.2.2]
    simp [Int.not_lt.mpr (Int.le_of_lt p),Int.not_lt.mpr (Int.le_of_lt q)]
  have b : (liftAmount c x).mantissa.natAbs + (liftAmount c y).mantissa.natAbs =
      (liftAmount c (sum x y)).mantissa.natAbs := by
    simp only [liftAmount,sum,Int.natAbs_mul,←Nat.add_mul]
    congr 1
    omega
  have lift := number_sum a z c f rfl j b
  simp only [add,if_neg nx,if_neg ny,if_neg ax,if_neg ay,if_neg nn,if_neg (show ¬ (liftAmount c x).exponent < (liftAmount c y).exponent by omega),lift,l]
  have w : decide ((sum x y).mantissa < 0) = false := by simp only [sum,decide_eq_false_iff_not]; omega
  rw [←w]
  have v := (normalized a z).2.1
  have r := (via_eq c _ _ (by unfold cap; omega)).trans (make_id a c)
  simpa only [viaNumber,lift_number a z c] using r

end XRPL.IouAmountExact
