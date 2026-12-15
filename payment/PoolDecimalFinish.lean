import PoolDecimalAlign

namespace XRPL.PoolDecimalFinish
open IouAmount (Scale Slot Aligned grow number depth corrected nonempty increment cap)
open IouAmountGrow (diff)
open PoolDecimalDown (value pair)
open PoolDecimalRecovery (exactGap)

variable {s : Scale} {a : Aligned} {e : Int} {q : Nat}

theorem exponent (s : Scale) (lo : -237 ≤ e) (b : Bool)
    (pos : 0 < (number ⟨s,.down⟩ false q e b).1) :
    -256 ≤ (number ⟨s,.down⟩ false q e b).2 := by
  rw [number] at pos ⊢
  split
  next zero => simp only [zero,if_true] at pos; exact False.elim (Nat.lt_irrefl 0 pos)
  · have l := (PoolDecimalDown.fit_down q b lo s).2
    unfold PoolSwapFee.digits at l
    generalize (if corrected ⟨s,.down⟩ then cap+3 else cap) = limit
    have h : -255 ≤ (IouAmount.fit (depth ⟨s,.down⟩) q e b).e := l
    dsimp only
    split
    · have g := (PoolDecimalDown.wide s (a := IouAmount.drop
        (IouAmount.fit (depth ⟨s,.down⟩) q e b)) (by simp only [IouAmount.drop]; omega)).2
      exact Int.le_trans (by simp only [IouAmount.drop]; omega) g
    · exact Int.le_trans (by omega) (PoolDecimalDown.wide s h).2

def finish (s : Scale) (a : Aligned) :=
  let c : IouAmount.Config := ⟨s,.down⟩
  let v := grow c 24 (diff a)
  let rem := nonempty v.g
  let dec := if corrected c then rem else increment c.mode a.signGuard v.q v.g
  let lo := 10^depth c
  let p := if !corrected c && dec then IouAmount.recover lo (v.q-1) v.e
    else (v.q - dec.toNat, v.e)
  let r := IouAmount.recover lo p.1 p.2
  number c false r.1 r.2 (corrected c && rem)

theorem final (s : Scale) (p : a.small < a.big) (l : -21 ≤ a.e)
    (u : a.g.digits < 10^16) (g : a.signGuard = true ∨ nonempty a.g = false) :
    pair (finish s a)*10^16 ≤ exactGap (diff a) ∧
    (0 < (finish s a).1 → -256 ≤ (finish s a).2) := by
  let c : IouAmount.Config := ⟨s,.down⟩
  let v := grow c 24 (diff a)
  have r := PoolDecimalRecovery.recover s (n := 24) (v := diff a)
    (by simp only [diff]; omega) u (by simp only [diff]; omega)
  obtain ⟨eq,pv,uv,lv,empty⟩ := r
  have low : -45 ≤ v.e := by
    apply Int.le_trans _ lv
    simp only [diff]
    omega
  let bit := nonempty v.g
  have dec : (if corrected c then bit else increment c.mode a.signGuard v.q v.g) = bit := by
    split
    · rfl
    · rcases g with j|j
      · simp [increment,c,j,bit]
      · have z : nonempty v.g = false := empty j
        simp [increment,c,z,bit]
  let m := 10^depth c
  let t := if !corrected c && bit then IouAmount.recover m (v.q-1) v.e
    else (v.q-bit.toNat,v.e)
  have tmp : pair t = value (v.q-bit.toNat) v.e ∧ -46 ≤ t.2 := by
    unfold t
    split
    next b =>
      have u := (Bool.and_eq_true _ _).mp b
      rw [u.2]
      have z := PoolDecimalDown.restore m (v.q-1) (e := v.e) (by omega)
      exact ⟨z.1,Int.le_trans (by omega) z.2⟩
    · exact ⟨rfl,by dsimp; omega⟩
  have w := PoolDecimalDown.restore m t.1 (e := t.2) (by omega)
  have lo : -237 ≤ (IouAmount.recover m t.1 t.2).2 := Int.le_trans (by omega) w.2
  have b := PoolDecimalRecovery.paid pv uv
  let out := IouAmount.recover m t.1 t.2
  have f : finish s a = number c false out.1 out.2 (corrected c && bit) := by
    unfold finish
    dsimp only
    rw [dec]
  rw [f]
  refine ⟨?_,exponent s lo _⟩
  have n := PoolDecimalDown.normalized out.1 (corrected c && bit) lo s
  have le : pair (number c false out.1 out.2 (corrected c && bit)) ≤ pair out := n
  have id : pair out = value (v.q-bit.toNat) v.e := w.1.trans tmp.1
  rw [id] at le
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_trans b (Nat.le_of_eq eq))

end XRPL.PoolDecimalFinish
