import IouAmountRound
import IouAmountLaw

namespace XRPL.IouAmountScale
open IouAmount IouAmountFit IouAmountLaw

variable {n d : Nat} {c : Config} {x : Amount}

theorem guard_scale (r d : Nat) (s : Bool) :
    IouAmount.guard (r*10) (d*10) s = IouAmount.guard r d s := by
  unfold IouAmount.guard
  rw [Nat.mul_right_comm r, Nat.mul_div_mul_right _ _ (by decide),Nat.mul_mod_mul_right]
  have : (r*10^16%d*10 != 0) = (r*10^16%d != 0) := by apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]; omega
  rw [this]

theorem floor_ten (p : 0 < n) : floorLog (n*10) = floorLog n + 1 := by
  obtain ⟨l,h⟩ := floor_bounds p
  apply floor_eq
  · rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ l
  · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right h (by decide)

theorem fit_ten (p : 0 < n) (k : Nat) (e : Int) (s : Bool) :
    fit k (n*10) (e-1) s = fit k n e s := by
  unfold fit
  rw [floor_ten p]
  dsimp
  by_cases h : k ≤ floorLog n
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (show k ≤ floorLog n+1 by omega),
      show floorLog n+1-k = floorLog n-k+1 by omega, Nat.pow_succ,Nat.pow_zero,
      Nat.mul_one,Nat.mul_one,Nat.mul_div_mul_right _ _ (by decide),
      Nat.mul_mod_mul_right,guard_scale]
    congr 1; omega
  · rw [Nat.sub_eq_zero_of_le (show floorLog n ≤ k by omega),
      Nat.sub_eq_zero_of_le (show floorLog n+1 ≤ k by omega),
      show k - floorLog n = (k - (floorLog n+1))+1 by omega,
      Nat.pow_succ, Nat.mul_comm (10^(k - (floorLog n+1))) 10, Nat.mul_assoc]
    congr 1; omega

theorem fit_scale (p : 0 < n) (k i : Nat) (e : Int) (s : Bool) :
    fit k (n*10^i) (e-i) s = fit k n e s := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,show e - ((i+1:Nat) : Int) = e-i-1 by omega,
      fit_ten (Nat.mul_pos p (Nat.pow_pos (by decide)))]
    exact ih

theorem fit_expand (p : 0 < n) (q : n ≤ cap) (e : Int) :
    fit 18 n e false =
      ⟨n * 10^(18 - floorLog n), e - (↑(18 - floorLog n) : Int), ⟨0,false⟩⟩ := by
  have l := (floor_bounds p).1
  have h : floorLog n ≤ 18 := by
    by_cases b : floorLog n ≤ 18
    · exact b
    · have := Nat.pow_le_pow_right (n := 10) (by decide) (show 19 ≤ floorLog n by omega)
      unfold cap at q
      omega
  simp [fit,Nat.sub_eq_zero_of_le h,IouAmount.guard,Nat.mod_one]

theorem round_empty (b : Bool) (e : Int) (n : Nat)
    (h : n ≤ cap) : roundWide c b ⟨n,e,⟨0,false⟩⟩ = recover (10^depth c) n e := by
  by_cases a : n < cap
  · simp [roundWide,increment_exact,Nat.not_le.mpr a]
  have v : n = cap := by omega
  subst n
  have u : 10^depth c ≤ cap := by unfold depth cap; split <;> decide
  have t : push ⟨0,false⟩ ((cap - cap)*10 / 3) = ⟨0,false⟩ := by decide
  simp [roundWide,increment_exact,t,show push ⟨0,false⟩ 0 = ⟨0,false⟩ by decide,
    recover, Nat.not_lt.mpr u]

theorem round_divisible (b : Bool) (e : Int)
    (l : 10^18 ≤ n) (u : n < 10^19) (h : n % 10 = 0)
    (s : depth c = 18) : number c b n e false = (n,e) := by
  have a := fit_exact l u e
  have z : n ≠ 0 := by omega
  unfold number
  rw [if_neg z,s,a]
  dsimp
  by_cases u₁ : n > (if corrected c then cap+3 else cap)
  · rw [if_pos u₁]
    have v : drop ⟨n,e,⟨0,false⟩⟩ = ⟨n/10,e+1,⟨0,false⟩⟩ := by simp [drop,push,h]
    rw [v,round_empty b _ _ (by unfold cap; omega),recover,s, if_pos (by omega)]
    congr 1
    · omega
    · omega
  · rw [if_neg u₁]
    by_cases small : n ≤ cap
    · rw [round_empty b _ _ small,recover,s,if_neg (by omega)]
    · have neq : ¬ n < cap + 3 := by unfold cap at *; omega
      simp only [roundWide,neq,decide_false,Bool.and_false,Bool.false_eq_true,if_false,increment_exact,Bool.not_false,if_true,recover,s,if_neg (Nat.not_lt.mpr l)]

theorem number_large (s : depth c = 18) (p : 0 < n) (q : n ≤ cap) (b : Bool) (e : Int) :
    number c b n e false = (n * 10^(18 - floorLog n),e-(↑(18-floorLog n):Int)) := by
  have a := fit_bounds p 18 e false
  rw [fit_expand p q e] at a
  dsimp only at a
  let t := 18 - floorLog n
  by_cases h : t = 0
  · simp only [t] at h
    rw [h,Nat.pow_zero,Nat.mul_one] at a
    rw [h,Nat.pow_zero,Nat.mul_one,Int.natCast_zero,Int.sub_zero]
    have j : ¬n > (if corrected c then cap+3 else cap) := by split <;> omega
    simp only [number,if_neg (Nat.ne_of_gt p),s,fit_expand p q,h,Nat.pow_zero,Nat.mul_one,
      Int.natCast_zero,Int.sub_zero,if_neg j,round_empty b _ _ q,recover,if_neg (Nat.not_lt.mpr a.1)]
  · have d : n * 10^t % 10 = 0 := by
      rw [show t = t-1+1 by omega,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod_left]
    have u : number c b n e false = number c b (n*10^t) (e-t) false := by
      have v : n * 10^t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos p (Nat.pow_pos (by decide)))
      simp only [number,if_neg (Nat.ne_of_gt p),if_neg v,fit_scale p]
    exact u.trans (round_divisible b _ a.1 a.2 d s)

theorem small_round (s : c.scale = .small) (b : Bool) (a : Slot)
    (l : 10^15 ≤ a.q) (u : a.q < 10^16) :
    roundWide c b a = carry (a.q + (increment c.mode b a.q a.g).toNat) a.e := by
  have j : a.q < cap := by unfold cap; omega
  have k : 10^depth c = 10^15 := by simp [depth,s]
  simp only [roundWide,corrected,s,show (Scale.small == Scale.large330) = false by decide,
    Bool.false_and, Bool.false_eq_true,if_false,k,j,decide_true,Bool.and_true,beq_self_eq_true,
    Bool.or_true,if_true]
  cases inc : increment c.mode b a.q a.g <;>
    simp only [Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false,decide_eq_true_eq,
      Bool.toNat_true,Bool.toNat_false,Nat.add_zero,carry,recover]
  all_goals repeat' split
  all_goals first | rfl | omega | congr 1 <;> omega

theorem small_number (s : c.scale = .small) {m : Int} (p : m ≠ 0) (e : Int) :
    number c (decide (m < 0)) m.natAbs e false = candidate c m e := by
  have l := fit_bounds (n := m.natAbs) (by omega) 15 e false
  have a : depth c = 15 := by simp [depth,s]
  have b : ¬(fit 15 m.natAbs e false).q > (if corrected c then cap+3 else cap) := by
    unfold cap; split <;> omega
  simp only [number,if_neg (show m.natAbs ≠ 0 by omega),a,if_neg b]
  exact small_round s _ _ l.1 l.2

theorem narrowed {n : Nat} (l : 10^15 ≤ n) (u : n < 10^16) (c : Config)
    (b : Bool) (e : Int) : make c (signed b n) e = pack b (n,e) := by
  have ab := signed_abs b n
  have a : decide (signed b n < 0) = b := by cases b <;> simp [signed] <;> omega
  rw [make_pack c (by omega) e, candidate_exact (by omega) (by omega),ab,a]

theorem reshaped {m : Int} (p : m ≠ 0) (c : Config) (i : Nat) (e : Int) :
    make c (signed (decide (m < 0)) (m.natAbs * 10^i)) (e - i) = make c m e := by
  let t := m.natAbs * 10^i
  let b := decide (m < 0)
  have a : 0 < t := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have q := signed_abs b t
  have v : signed b t ≠ 0 := by omega
  have h : decide (signed b t < 0) = b := by cases eq : b <;> simp [signed,a] <;> omega
  rw [make_pack c v,make_pack c p, h]
  simp only [candidate,h,q,t,fit_scale (show 0 < m.natAbs by omega)]
  rfl

def viaNumber (c : Config) (m e : Int) : Except Error Amount :=
  let b := decide (m < 0)
  let v := number c b m.natAbs e false
  make c (signed b v.1) v.2

theorem via_eq (c : Config) (m e : Int) (q : m.natAbs ≤ cap) :
    viaNumber c m e = make c m e := by
  by_cases z : m = 0
  · simp [z,viaNumber,number,signed,make]
  dsimp only [viaNumber]
  by_cases s : c.scale = .small
  · rw [small_number s z e]
    have ⟨l,u,_⟩ := candidate_bounds z e c
    exact (narrowed l u c _ _).trans (make_pack c z e).symm
  · have h : depth c = 18 := by simp [depth,s]
    rw [number_large h (by omega) q]
    exact reshaped z c _ _

theorem lift_number (a : Normal x) (p : x.mantissa ≠ 0) (c : Config) :
    number c (decide (x.mantissa < 0)) x.mantissa.natAbs x.exponent false =
      ((liftAmount c x).mantissa.natAbs,(liftAmount c x).exponent) := by
  have ⟨l,u,_⟩ := IouAmountOrder.normalized a p
  by_cases s : c.scale = .small
  · simp [small_number s p,candidate_exact l u,liftAmount,depth,s]
  · have h : depth c = 18 := by simp [depth,s]
    rw [number_large h (by omega) (by unfold cap; omega),floor_eq l u]
    simp [liftAmount,h,Int.natAbs_mul]

end XRPL.IouAmountScale
