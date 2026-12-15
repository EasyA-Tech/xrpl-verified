import PoolSwap

/-! Cross-multiplied bounds for nonnegative rational amounts in arbitrary
common units on each side. Inputs do not need identical denominations. -/
namespace XRPL.PoolSwapExact

def scale : Nat := 100000

def weight (t : Nat) := scale - t

def reserve (a x t : Nat) := a*scale + x*weight t

def output (a b x t : Nat) := b*(x*weight t) / reserve a x t

def ceil (n d : Nat) := (n+d-1)/d

def input (a b y t : Nat) := ceil (y*(a*scale)) ((b-y)*weight t)

/-- The fee is withheld from the effective input for the invariant check. -/
def Safe (a b x y t : Nat) :=
  b*(a*scale) ≤ (b-y)*reserve a x t

def Product (a b x y : Nat) := a*b ≤ (a+x)*(b-y)

variable {a b x y t n d r : Nat}

theorem positive (h : t ≤ 1000) : 0 < weight t := by unfold weight scale; omega

theorem ceil_le (p : 0 < d) : ceil n d ≤ x ↔ n ≤ x*d := by
  rw [ceil,Nat.div_le_iff_le_mul p]
  omega

theorem reserve_pos (p : 0 < a) (x t : Nat) : 0 < reserve a x t :=
  Nat.lt_of_lt_of_le (Nat.mul_pos p (by decide)) (Nat.le_add_right _ _)

theorem retained (p : 0 < a) (q : 0 < b) (h : Safe a b x y t) : y < b := by
  by_cases e : y < b
  · exact e
  unfold Safe at h
  rw [Nat.sub_eq_zero_of_le (by omega : b ≤ y),Nat.zero_mul] at h
  have := Nat.mul_pos q (Nat.mul_pos p (by decide : 0 < scale))
  omega

theorem active (l : y ≤ b) : Safe a b x y t ↔ y*(a*scale) ≤ x*((b-y)*weight t) := by
  rw [Safe,reserve,Nat.mul_add (b-y),
      show b*(a*scale) = (b-y)*(a*scale) + y*(a*scale) by rw [← Nat.add_mul,Nat.sub_add_cancel l],
      Nat.mul_left_comm (b-y) x]
  omega

theorem forward (p : 0 < a) (q : 0 < b) :
    y ≤ output a b x t ↔ Safe a b x y t := by
  rw [output,Nat.le_div_iff_mul_le (reserve_pos p x t),Safe,Nat.sub_mul]
  have h := Nat.mul_pos q (Nat.mul_pos p (by decide : 0 < scale))
  rw [reserve,Nat.mul_add b]
  omega

theorem reverse (u : y < b) (fee : t < scale) :
    input a b y t ≤ x ↔ Safe a b x y t := by
  rw [input,ceil_le (Nat.mul_pos (by omega) (by unfold weight; omega)),active (Nat.le_of_lt u)]

theorem dual (p : 0 < a) (u : y < b) (fee : t < scale) :
    y ≤ output a b x t ↔ input a b y t ≤ x := by
  rw [forward p (by omega),reverse u fee]

theorem maximal (p : 0 < a) (q : 0 < b) (x t : Nat) :
    Safe a b x (output a b x t) t ∧ output a b x t < b ∧
      ¬ Safe a b x (output a b x t + 1) t := by
  have f := (forward (x := x) (t := t) p q).mp (Nat.le_refl _)
  exact ⟨f,retained p q f,fun k => (Nat.not_succ_le_self _) ((forward p q).mpr k)⟩

theorem minimal (u : y < b) (fee : t < scale) (a : Nat) :
    Safe a b (input a b y t) y t ∧
    (∀ x, x < input a b y t → ¬ Safe a b x y t) :=
  ⟨(reverse u fee).mp (Nat.le_refl _),fun _ h ok => (Nat.not_le_of_gt h) ((reverse u fee).mpr ok)⟩

theorem reserve_fee (h : t ≤ scale) (a x : Nat) :
    reserve a x t + x*t = (a+x)*scale := by
  rw [reserve,weight,Nat.add_assoc,←Nat.mul_add,Nat.sub_add_cancel h,Nat.add_mul]

theorem invariant (fee : t ≤ scale) :
    Safe a b x y t ↔ a*b*scale + x*t*(b-y) ≤ (a+x)*(b-y)*scale := by
  rw [Safe,Nat.mul_comm b,Nat.mul_right_comm a scale b,
    Nat.mul_right_comm (a+x) (b-y) scale,←reserve_fee fee,Nat.add_mul,Nat.mul_comm (b-y)]
  omega

theorem product (fee : t ≤ scale) (h : Safe a b x y t) : Product a b x y := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < scale by decide)
  exact Nat.le_trans (Nat.le_add_right _ _) ((invariant fee).mp h)

theorem strict (p : 0 < a) (q : 0 < b) (move : 0 < x) (charge : 0 < t)
    (fee : t ≤ scale) (h : Safe a b x y t) : a*b < (a+x)*(b-y) := by
  have l := retained p q h
  have inc := Nat.mul_pos (Nat.mul_pos move charge) (show 0 < b-y by omega)
  have v := (invariant fee).mp h
  exact Nat.lt_of_mul_lt_mul_right (a := scale) (by omega)

theorem monotone (p : 0 < a) (q : 0 < b) (h : x ≤ n) (t : Nat) :
    output a b x t ≤ output a b n t := by
  rw [forward p q]
  have v := (maximal p q x t).1
  exact Nat.le_trans v (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _))

theorem fee_le (p : 0 < a) (q : 0 < b) (h : t ≤ r) (x : Nat) :
    output a b x r ≤ output a b x t := by
  rw [forward p q]
  have v := (maximal p q x r).1
  have k : weight r ≤ weight t := by unfold weight; omega
  exact Nat.le_trans v (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ k) _))

end XRPL.PoolSwapExact
