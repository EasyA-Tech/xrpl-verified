import PoolDecimalFit

namespace XRPL.PoolDecimalQuotient
open IouAmount (Scale number floorLog)
open PoolSwapFee (digits high)
open PoolDecimalDown PoolDecimalUp PoolDecimalFit
open LegacyMptNumber (divided)

def tail (n d : Nat) := (n%d)*10^5
def more (n d : Nat) := tail n d / d
def sticky (n d : Nat) := tail n d % d != 0
def ceiling (n d : Nat) := n/d*10^5 + more n d + (sticky n d).toNat

variable {s : Scale} {e f : Int} {a b n d : Nat}

theorem covers (n : Nat) (p : 0 < d) : n*10^5 ≤ ceiling n d*d := by
  have t := Nat.div_add_mod n d
  have u := Nat.div_add_mod (tail n d) d
  rw [Nat.mul_comm] at t u
  have r := Nat.mod_lt (tail n d) p
  have eq : n*10^5 = n/d*10^5*d + tail n d := by
    have z := congrArg (fun v => v*10^5) t
    dsimp only at z
    rw [Nat.add_mul,Nat.mul_right_comm (n/d)] at z
    exact z.symm
  rw [eq,ceiling,Nat.add_mul,Nat.add_mul,Nat.add_assoc]
  apply Nat.add_le_add_left
  unfold more sticky
  by_cases h : tail n d % d = 0
  · rw [show (tail n d % d != 0) = false by simp only [h]; exact bne_self_eq_false _]; simp; omega
  · rw [show (tail n d % d != 0) = true from bne_iff_ne.mpr h]; simp; omega

theorem precision (s : Scale) (k : Nat) (h : 10^18 ≤ n*10^k) :
    digits s - floorLog n ≤ k := by
  have l := high s
  have p : 0 < n := by
    by_cases z : n = 0
    · rw [z,Nat.zero_mul] at h; omega
    · omega
  have u := (IouAmountFit.floor_bounds p).2
  by_cases z : digits s - floorLog n ≤ k
  · exact z
  have q := Nat.mul_lt_mul_of_pos_right u (show 0 < 10^k by exact Nat.pow_pos (by decide))
  rw [←Nat.pow_add] at q
  have := Nat.pow_le_pow_right (n := 10) (by decide)
    (show floorLog n + 1 + k ≤ 18 by omega)
  omega

theorem form (m : Modern s) (a b : Nat) (e f : Int) :
    let n := a * 10^17
    let c := more n b
    divided ⟨s,.up⟩ (a,e) (b,f) =
      number ⟨s,.up⟩ false (if c ≠ 0 then n/b*10^5+c else n/b)
        (if c ≠ 0 then e-f-17-5 else e-f-17) (sticky n b) := by
  by_cases z : a*10^17%b = 0
  · rcases m with rfl|rfl <;> simp [divided,more,sticky,tail,z]
  · have active : (s != Scale.small && (s == Scale.large320 || s == Scale.large330)) = true := by
      rcases m with rfl|rfl <;> decide
    simp only [Bool.and_eq_true] at active
    simp only [divided,more,sticky,tail,active.1,active.2,bne_iff_ne.mpr z,Bool.true_and,
      Bool.and_true,bne_iff_ne]

theorem quotient (m : Modern s) (size : 10^13 ≤ a*10^17/b) (h : -215 ≤ e-f) :
    value (ceiling (a*10^17) b) (e-f-22) ≤ pair (divided ⟨s,.up⟩ (a,e) (b,f)) := by
  rw [form m]
  let n := a*10^17
  change 10^13 ≤ n/b at size
  rw [ceiling,show e-f-22 = e-f-17-5 by omega]
  split
  · have lo : 10^18 ≤ (n/b*10^5 + more n b)*10^0 := by omega
    have z := number_bound m (show 0 < n/b*10^5 + more n b by omega)
      (e := e-f-17-5) (by omega) (precision s 0 lo) (by omega) (sticky n b)
    simp only [Nat.pow_zero,Nat.mul_one,Int.natCast_zero,Int.sub_zero] at z
    exact z
  next no =>
    have no' : more (a*10^17) b = 0 := by omega
    rw [no',Nat.add_zero]
    exact number_bound m (show 0 < n/b by omega) (e := e-f-17)
      (by omega) (precision s 5 (by omega)) (by omega) (sticky n b)

end XRPL.PoolDecimalQuotient
