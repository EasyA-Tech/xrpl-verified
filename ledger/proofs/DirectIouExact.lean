import DirectIouParity

/-! An exact, non-parity round trip when the quality products are already
    representable in the same decimal exponent and have no remainder. -/
namespace XRPL.DirectIouExact
open DirectIou DirectIouRun DirectIouQuote
open IouAmount (Config Amount Normal signum lt mulRatio)
open IouAmountOrder (units lt_iff)

def Product (x y : Amount) (num den : Nat) :=
  x.exponent = y.exponent ∧ x.mantissa * (num : Int) = y.mantissa * den

def Exact (q : Nat × Nat) (a : Cache) :=
  Product a.moved a.pay q.1 one ∧ Product a.moved a.get q.2 one

variable {cfg : Config} {x y k : Amount} {num den : Nat}
  {c : Context} {f : Facts} {d : Bool} {a : Cache}

theorem flip (h : Product x y num den) : Product y x den num :=
  ⟨h.1.symm,h.2.symm⟩

theorem scaled (h : Product x y num den) (ok : Normal y) (p : 0 < den) :
    IouAmount.scaled x num den = ⟨y.mantissa.natAbs,y.exponent,false⟩ := by
  have eq := congrArg Int.natAbs h.2
  simp only [Int.natAbs_mul,show ∀ n : Nat, Int.natAbs n = n from fun _ => rfl] at eq
  rw [IouAmount.scaled,eq,h.1]
  exact IouAmountLaw.scaled_equal ok p

theorem exact (cfg : Config) (h : Product x y num den) (input : 0 ≤ x.mantissa)
    (output : Whole y) (p : 0 < den) (up : Bool) : mulRatio cfg x num den up = .ok y := by
  have sign : IouAmount.signed false y.mantissa.natAbs = y.mantissa := by
    simpa [Int.not_lt.mpr output.2] using IouAmountFit.signed_self y.mantissa
  simp [mulRatio,Nat.ne_of_gt p,scaled h output.1 p,Int.not_lt.mpr input,
    sign,IouAmountLaw.make_id output.1 cfg,IouAmount.adjust]

theorem price (h : Product x y num den) :
    units x * (num : Int) = units y * (den : Int) := by
  rw [units,units,h.1,Int.mul_right_comm,Int.mul_right_comm y.mantissa,h.2]

theorem round_trip (h : Exact (qualities c f d false) a)
    (same : qualities c f d true = qualities c f d false)
    (rates : 0 < f.rate) (dir : a.redeems = d)
    (good : Good a) (p : 0 < signum k) (le : lt k a.moved = false)
    (rev : maxFlow cfg c f a.get = .ok (k,d))
    (fwd : maxFlow cfg c f a.moved = .ok (k,d)) :
    reverse cfg c f a.get = .ok (send c a) ∧ forward cfg c f a a.pay = .ok (send c a) ∧
    validate cfg c f (some a) a.pay = .ok (true,some (send c a)) := by
  obtain ⟨src,dst⟩ := DirectIouQuality.positive (c:=c) (d:=d) (q:=false) rates
  have onePos : 0 < one := by decide
  have quoted : Reverse cfg (qualities c f d false) d k a.get a :=
    ⟨dir,_,exact cfg (flip h.2) good.2.2.2 good.2.1 dst true,
      exact cfg h.1 good.2.1.2 good.1 onePos true,.inl ⟨le,rfl,rfl⟩⟩
  have offered : Forward cfg (qualities c f d true) d k a.pay a := by
    rw [same]
    exact ⟨dir,_,exact cfg (flip h.1) good.1.2 good.2.1 src false,
      exact cfg h.2 good.2.1.2 good.2.2 onePos false,.inl ⟨le,rfl,rfl⟩⟩
  have actual : forward cfg c f a a.pay = .ok (send c a) :=
    (proceed fwd).trans (visit.mpr (.inr ⟨p,_,_,offered,DirectIouCache.steady cfg _,rfl⟩))
  refine ⟨(start rev).mpr (.inr ⟨p,_,quoted,rfl⟩),actual,(diagnostic fwd).mpr ⟨actual,?_⟩⟩
  simp [valid,le,send,StepNear.same]

end XRPL.DirectIouExact
