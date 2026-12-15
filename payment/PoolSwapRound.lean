import PoolSwapConvert

namespace XRPL.PoolSwapRound
open IouAmount (Scale Config Mode cap)
open PoolSwap PoolSwapTrace PoolSwapConvert
open LegacyMptNumber (rounded external)
open PoolSwapFee (embed)

variable {s : Scale} {k ki ko : Kind} {a b x y : Amount} {c : Config} {m : Mode} {t : Nat}

def Precise (x : Amount) : Prop := x.mantissa.natAbs ≤ cap ∨ x.mantissa.natAbs % 10 = 0

def exported (x : Amount) : Amount :=
  let v := external x.mantissa.natAbs x.exponent
  embed v.1 v.2

theorem value (r : Precise x) (p : 0 ≤ x.mantissa) (e : -256 ≤ x.exponent) :
    units (exported x) = units x := by
  have q : x.mantissa.toNat = x.mantissa.natAbs := by omega
  by_cases z : x.mantissa.natAbs > cap
  · have l : x.mantissa.natAbs % 10 = 0 := Or.resolve_left r (by omega)
    have id := Nat.div_add_mod x.mantissa.natAbs 10
    rw [l,Nat.add_zero] at id
    simp only [exported,external,z,if_true,embed,units,q,
      show ∀ n : Nat, (n:Int).toNat = n by intro n; rfl,
      show (x.exponent + 1 + 256).toNat = (x.exponent+256).toNat + 1 by omega,
      Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm _ 10,←Nat.mul_assoc,id]
  · simp [exported,external,z,embed,units,q]

theorem lower (m : Nat) (e : Int) :
    let n := m*10^e.toNat
    let d := 10^(-e).toNat
    let v := rounded .down m e
    v*d ≤ n ∧ n < v*d+d := by
  let n := m*10^e.toNat
  let d := 10^(-e).toNat
  have j := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at j
  have w := Nat.mod_lt n (show 0 < d by exact Nat.pow_pos (by decide))
  change n/d*d ≤ n ∧ n < n/d*d+d
  omega

theorem upper (m : Nat) (e : Int) :
    let n := m*10^e.toNat
    let d := 10^(-e).toNat
    let v := rounded .up m e
    n ≤ v*d ∧ v*d < n+d := by
  let n := m*10^e.toNat
  let d := 10^(-e).toNat
  have j := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at j
  have p : 0 < d := Nat.pow_pos (by decide)
  have w := Nat.mod_lt n p
  let rise := IouAmount.increment .up false (n/d) (IouAmount.guard (n%d) d false)
  have u : rise = true ↔ n%d ≠ 0 := by
    simp [rise,IouAmount.increment,IouAmountRound.rem_iff p]
  change n ≤ (n/d + rise.toNat)*d ∧ (n/d + rise.toNat)*d < n+d
  cases v : rise <;> simp only [v,true_iff,false_iff,Bool.false_eq_true,Bool.toNat_true,
    Bool.toNat_false,Nat.add_mul,Nat.zero_mul,Nat.one_mul] at u ⊢ <;> omega

theorem directions {v : Nat} {e : Int} (l : -256 ≤ e) (h : m = .down ∨ m = .up) :
    let z := rounded m v e
    let a := units (embed v e)
    (m = .down → z*grid ≤ a ∧ a < z*grid+grid) ∧
    (m = .up → a ≤ z*grid ∧ z*grid < a+grid) := by
  let den := 10^(-e).toNat
  let n := v*10^e.toNat
  have p : 0 < den := Nat.pow_pos (by decide)
  have r : units (embed v e)*den = n*grid := ratio (x := embed v e) l
  have j (z : Nat) : z*grid*den = z*den*grid := by ac_rfl
  have w : grid*den = den*grid := Nat.mul_comm ..
  rcases h with rfl|rfl
  · refine ⟨fun _ => ⟨?_,?_⟩,by simp⟩
    · apply Nat.le_of_mul_le_mul_right _ p
      rw [j,r]
      exact Nat.mul_le_mul_right _ (lower v e).1
    · apply Nat.lt_of_mul_lt_mul_right (a := den)
      rw [r,Nat.add_mul,j,w,←Nat.add_mul]
      exact Nat.mul_lt_mul_of_pos_right (lower v e).2 positive
  · refine ⟨by simp,fun _ => ⟨?_,?_⟩⟩
    · apply Nat.le_of_mul_le_mul_right _ p
      rw [j,r]
      exact Nat.mul_le_mul_right _ (upper v e).1
    · apply Nat.lt_of_mul_lt_mul_right (a := den)
      rw [j,Nat.add_mul,r,w,←Nat.add_mul]
      exact Nat.mul_lt_mul_of_pos_right (upper v e).2 positive

theorem directed (i : k ≠ .iou) (r : Precise x) (p : 0 ≤ x.mantissa)
    (e : -256 ≤ x.exponent) (h : m = .down ∨ m = .up)
    (hit : typed c k x m = some y) :
    (m = .down → units y ≤ units x ∧ units x < units y + grid) ∧
    (m = .up → units x ≤ units y ∧ units y < units x + grid) := by
  obtain ⟨n,rfl,_,⟨z,rfl⟩|⟨_,rfl⟩⟩ := typed_integer i hit
  · simp [units,z,integral,positive]
  · rw [integral_units,←value r p e]
    have low : -256 ≤ (external x.mantissa.natAbs x.exponent).2 := by
      unfold external
      split <;> simp only <;> omega
    exact directions low h

end XRPL.PoolSwapRound
