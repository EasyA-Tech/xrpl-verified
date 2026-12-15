import PoolSwapIntegral

namespace XRPL.PoolSwapReverse
open PoolSwap PoolSwapTrace PoolSwapFee PoolSwapIntegral PoolSwapRound
open PoolSwapExact (Safe)
open IouAmount (Scale)

variable {s : Scale} {ki ko : Kind} {a b x y t : Nat}

def diff (s : Scale) (b y : Nat) := PoolSwap.cast ⟨s,.up⟩ (integral (b-y))

def ratio (s : Scale) (a b y : Nat) :=
  divided ⟨s,.up⟩ (numerator s (integral a) (integral b)) (diff s b y)

def extra (s : Scale) (a b y : Nat) :=
  minus ⟨s,.up⟩ (ratio s a b y) (PoolSwap.cast ⟨s,.up⟩ (integral a))

def gross (s : Scale) (a b y t : Nat) :=
  divided ⟨s,.up⟩ (extra s a b y) (factor s t)

def Rounded (s : Scale) (a b y t : Nat) :=
  let r := ratio s a b y
  let z := extra s a b y
  let w := gross s a b y t
  units (numerator s (integral a) (integral b))*grid ≤ units r*units (diff s b y) ∧
  units r ≤ units z + units (PoolSwap.cast ⟨s,.up⟩ (integral a)) ∧
  units z * grid ≤ units w * units (factor s t) ∧
  Precise w ∧ -256 ≤ w.exponent

theorem difference_exact (k : ko ≠ .iou) (valid : y < b) (s : Scale) :
    difference s ko (integral b) (integral y) = some (integral (b-y)) := by
  simp [difference,k,integral,Int.ofNat_sub (Nat.le_of_lt valid)]

theorem nonempty {r z : Nat} (p : 0 < a) (req : 0 < y) (valid : y < b)
    (dv : b*grid*(a*grid) ≤ r*((b-y)*grid)) (sub : r ≤ z+a*grid) : 0 < z := by
  apply Nat.lt_of_not_ge
  intro hz
  have le : r ≤ a*grid := by omega
  have lt := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (show b-y < b by omega) positive)
    (Nat.mul_pos p positive)
  rw [Nat.mul_comm r] at dv
  exact Nat.not_le_of_lt lt (Nat.le_trans dv (Nat.mul_le_mul_left _ le))

theorem safe (p : 0 < a) (req : 0 < y) (valid : y < b) (h : t ≤ 1000)
    (r : a*b < 10^digits s) (k : ki ≠ .iou) (j : ko ≠ .iou)
    (rounding : Rounded s a b y t) (hit : outUnits s ki ko a b y t = some x) :
    Safe a b x y t := by
  have ra := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (show 0 < b by omega)) r
  have rb := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left b p) r
  have hd : units (diff s b y) = (b-y)*grid :=
    amount (by omega) (by omega) .up
  have np : b*grid*(a*grid) ≤ units (numerator s (integral a) (integral b))*grid := by
    rw [reserves p (by omega) r]
    exact Nat.le_of_eq (by ac_rfl)
  obtain ⟨dv,sub,last,prec,e⟩ := rounding
  rw [amount p ra] at sub
  have gp := Nat.le_trans np dv
  rw [hd] at gp
  have z := nonempty p req valid gp sub
  have pos : ¬ (extra s a b y).mantissa < 0 := by
    unfold units at z
    exact fun neg => by rw [Int.toNat_of_nonpos (by omega),Nat.zero_mul] at z; omega
  rw [outUnits,swapOut,difference_exact j valid] at hit
  change (if (integral (b-y)).mantissa ≤ 0 then some (maximum ki)
    else if (extra s a b y).mantissa < 0 then some (zero ki)
    else typed ⟨s,.up⟩ ki (gross s a b y t) .up).map
      (fun z => z.mantissa.toNat) = some x at hit
  rw [if_neg (by simp only [integral]; omega),if_neg pos] at hit
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some.mp hit
  have conv := ((directed k prec (Int.ofNat_nonneg _) e (.inr rfl) hu).2 rfl).1
  obtain ⟨n,rfl,_⟩ := PoolSwapConvert.typed_integer k hu
  rw [integral_units] at conv
  have bound : units (diff s b y) ≤ b*grid-y*grid := by rw [hd,Nat.sub_mul]; exact Nat.le_refl _
  exact (PoolSwapBounds.rescaled positive positive).mp
    (PoolSwapBounds.reverse positive np dv bound sub (Nat.le_refl _)
      (Nat.le_of_eq (PoolSwapFactor.units_factor s h)) last conv)

end XRPL.PoolSwapReverse
