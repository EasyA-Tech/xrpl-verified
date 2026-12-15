import PoolShape
import PoolSwapConvert

namespace XRPL.PoolFib
open PoolFlow PoolSelect
open PoolOffer (Pair Offer)
open PoolSwapConvert (Fits)
variable {p : Pool} {c : Context} {f : Facts} {b a : Pair} {cfg : IouAmount.Config}
  {target : Option Nat} {o : Offer}

def number : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n+2 => number (n+1) + number n

theorem schedule : fib = (List.range 30).map number := by
  decide

theorem next (n : Nat) : number n < number (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : ∀ k, 0 < number k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k h =>
        match k with
        | 0 => decide
        | 1 => decide
        | r+2 =>
          rw [number]
          have := h r (by omega)
          omega
    rw [show number (n+1+1) = number (n+1) + number n from rfl]
    have := pos n
    omega

theorem table {n : Nat} (h : n < 30) : fib[n]? = some (number n) := by
  simp [schedule,h]

theorem index (i : Nat) (one : 0 < i) (cap : i < 30) :
    i-1 < 29 ∧ fib[i-1]? = some (number (i-1)) ∧ number (i-1) ≤ 832040 := by
  have hi : i-1 ≤ 28 := by omega
  have last : number 28 = 832040 := by decide
  have inc : ∀ n m, n ≤ m → number n ≤ number m := by
    intro n m k
    induction k with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (next _))
  exact ⟨by omega,table (by omega),last ▸ inc _ _ hi⟩

theorem seed :
    first p cfg = some a ↔
    PoolSwap.scaleBy cfg p.ki p.initial.pay 25 (-5) .up = some a.pay ∧
    PoolSwap.swapIn cfg.scale p.ki p.ko p.initial.pay p.initial.get a.pay p.fee = some a.get := by
  simp [first,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨x,k,y,j,rfl⟩
    exact ⟨k,j⟩
  rintro ⟨u,v⟩
  exact ⟨_,u,_,v,rfl⟩

theorem first_fits (h : first p cfg = some a) : Fits p.ki a.pay ∧ Fits p.ko a.get :=
  ⟨PoolSwapConvert.scale_fits (seed.mp h).1,PoolSwapConvert.in_fits (seed.mp h).2⟩

theorem start (z : c.iters = 0) : sequence p c cfg b = first p cfg := by
  simp [sequence,z]

theorem later (lo : 0 < c.iters) (hi : c.iters < 30) :
    sequence p c cfg b = some a ↔
      ∃ s, first p cfg = some s ∧
      PoolSwap.scaleFib cfg p.ko s.get (number (c.iters - 1)) = some a.get ∧
      IouAmount.lt a.get b.get = true ∧
      PoolSwap.swapOut cfg.scale p.ki p.ko b.pay b.get a.get p.fee = some a.pay := by
  simp [sequence,Nat.ne_of_gt lo,(index c.iters lo hi).2.1,bind,Option.bind_eq_some]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,i,lt,x,g,rfl⟩
    exact ⟨i,lt,g⟩
  rintro ⟨i,lt,g⟩
  exact ⟨_,i,lt,_,g,rfl⟩

theorem issued (h : get p c f b target = some (some o)) (multi : c.multi = true)
    (pos : 0 < c.iters) :
    IouAmount.lt o.amounts.get b.get = true ∧ Fits p.ki o.amounts.pay ∧
    ∃ s, first p f.config = some s ∧
      PoolSwap.scaleFib f.config p.ko s.get (number (c.iters-1)) = some o.amounts.get := by
  have good := eligible.mp h
  obtain ⟨a,u,_,rfl⟩ := (multiple multi).mp good.2.2.2.1
  obtain ⟨s,v,x,y,z⟩ := (later pos good.1).mp u
  exact ⟨y,PoolSwapConvert.out_fits z,s,v,x⟩

end XRPL.PoolFib
