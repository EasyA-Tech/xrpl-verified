import LegacyMptNumberLaw
import PoolSwapFactor

namespace XRPL.PoolSwapConvert
open IouAmount (Scale Config Mode cap)
open PoolSwap PoolSwapTrace
open LegacyMptNumber (rounded external)

variable {s : Scale} {k ki ko : Kind} {a b x y : Amount} {c : Config} {m : Mode} {t : Nat}

def num (x : Amount) := x.mantissa.toNat * 10^x.exponent.toNat

def den (x : Amount) : Nat := 10^(-x.exponent).toNat

theorem den_pos (x : Amount) : 0 < den x := Nat.pow_pos (by decide)

theorem ratio (p : -256 ≤ x.exponent) : units x * den x = num x * grid := by
  rw [units,den,num,grid,Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
  congr 2
  omega

def Fits (k : Kind) (a : Amount) : Prop :=
  0 ≤ a.mantissa ∧ if k = .iou then IouAmount.Normal a
    else a.exponent = 0 ∧ a.mantissa ≤ cap

theorem declared (h : valid k a) : Fits k a := by
  cases k <;> simp [Fits,valid,maximum,integral,cap] at * <;> first | exact h | omega

theorem range (h : Fits k a) : -256 ≤ a.exponent ∧ a.mantissa.natAbs ≤ cap := by
  unfold Fits at h
  split at h
  · rcases h.2 with z | w
    · rw [z]; decide
    · unfold cap; omega
  · omega

theorem fraction (h : Fits k a) :
    units a * den a = num a * grid ∧ (0 < units a ↔ 0 < a.mantissa) := by
  have low := (range h).1
  have p := h.1
  have e := (scaled low h.1).2.1
  exact ⟨ratio low,by omega⟩

theorem fits_integral (h : k ≠ .iou) {n : Nat} (p : n ≤ cap) : Fits k (integral n) := by
  simp [Fits,h,integral,p]

theorem fits_zero (k : Kind) : Fits k (zero k) := by
  cases k <;> simp [Fits,zero,integral,IouAmount.zero,StepNear.zero,IouAmount.Normal,
    StepNear.Normal]

theorem fits_maximum (k : Kind) : Fits k (maximum k) := by
  cases k <;> simp [Fits,maximum,integral,cap,IouAmount.Normal,StepNear.Normal]

theorem typed_integer (k0 : k ≠ .iou) (hit : typed c k x m = some y) :
    ∃ n, y = integral n ∧ n ≤ cap ∧ (x.mantissa = 0 ∧ n = 0 ∨
      x.mantissa ≠ 0 ∧ n = rounded m (external x.mantissa.natAbs x.exponent).1
        (external x.mantissa.natAbs x.exponent).2) := by
  rw [typed,if_neg k0] at hit
  split at hit
  · exact ⟨0,(Option.some.inj hit).symm,Nat.zero_le _,.inl ⟨by assumption,rfl⟩⟩
  · rename_i p
    obtain ⟨n,h,e⟩ := Option.map_eq_some.mp hit
    refine ⟨n,e.symm,LegacyMptNumberLaw.integral_bound h,.inr ⟨p,?_⟩⟩
    simp only [LegacyMptNumber.integral,magnitude] at h
    split at h
    · contradiction
    · exact (Option.some.inj h).symm

theorem typed_fits (p : 0 ≤ x.mantissa) (hit : typed c k x m = some y) : Fits k y := by
  by_cases k0 : k = .iou
  · rw [typed,if_pos k0] at hit
    cases h : IouAmount.make c x.mantissa x.exponent with
    | error _ => rw [h] at hit; contradiction
    | ok z =>
      rw [h] at hit
      cases hit
      exact ⟨IouAmountLaw.make_nonneg p h,by rw [if_pos k0]; exact IouAmountFit.make_normal h⟩
  · obtain ⟨n,rfl,v,_⟩ := typed_integer k0 hit
    exact fits_integral k0 v

theorem positive_wrap (v : Nat × Int) : 0 ≤ (wrap v).mantissa := Int.ofNat_nonneg _

theorem scale_fits {n : Nat} {e : Int} (hit : scaleBy c k a n e m = some y) : Fits k y :=
  typed_fits (positive_wrap _) hit

theorem in_fits (hit : swapIn s ki ko a b x t = some y) : Fits ko y := by
  unfold swapIn at hit
  dsimp only at hit
  split at hit
  · cases hit; exact fits_zero _
  · split at hit
    · cases hit; exact fits_zero _
    · exact typed_fits (Int.le_of_not_gt (by assumption)) hit

theorem out_fits (hit : swapOut s ki ko a b y t = some x) : Fits ki x := by
  unfold swapOut at hit
  dsimp only at hit
  cases e : difference s ko b y with
  | none => rw [e] at hit; contradiction
  | some z =>
    simp only [e,bind,Option.some_bind] at hit
    split at hit
    · cases hit; exact fits_maximum _
    · split at hit
      · cases hit; exact fits_zero _
      · exact typed_fits (positive_wrap _) hit

theorem clip (s : Scale) (ki ko : Kind) (b y a z : Amount) (t : Nat)
    (g : difference s ko b y = some z) (h : z.mantissa ≤ 0) :
    swapOut s ki ko a b y t = some (maximum ki) := by
  simp [swapOut,g,h]

theorem empty (s : Scale) (ki ko : Kind) (a b x : Amount) (t : Nat)
    (g : (denominator s a x t).mantissa ≤ 0) :
    swapIn s ki ko a b x t = some (zero ko) := by
  simp [swapIn,g]

end XRPL.PoolSwapConvert
