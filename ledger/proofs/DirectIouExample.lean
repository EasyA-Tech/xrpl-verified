import DirectIouExact
import DirectIouPath

/-! Direct issuance with a transfer fee and a destination quality
    below parity. All four products are exact in every Number mode. -/
namespace XRPL.DirectIouExample
open DirectIou
open IouAmount (Config Amount Normal)
open DirectIouExact (Product Exact round_trip)

def frame : RouteFactory.Frame :=
  ⟨⟨0,7,8,.issue 2 84,none,none,[],true,true,.payment,7,false,none⟩,
    true,[.direct 7 84 2],true⟩
def c := DirectIouPath.context frame 84 8 2
def amount (n : Nat) : Amount := ⟨n * 10^14,-14⟩
def row : DirectIouPath.Row :=
  ⟨⟨true,true⟩,⟨false,false⟩,IouAmount.zero,amount 90,IouAmount.zero,
    {lowIn := some 800000000}⟩
def fees : StepPolicyFees.View := ⟨fun _ => some 1100000000,fun _ _ => none⟩
def facts := DirectIouPath.read c (some row) id fees {prevRev := true,prevFwd := true}
def a : Cache := ⟨amount 55,amount 50,amount 40,false⟩

theorem conditions : qualities c facts false false = (1100000000,800000000) ∧
    qualities c facts false true = (1100000000,800000000) ∧
    upper c facts (some a) true = ((1100000000,800000000),false) := by decide

theorem charged : Exact (qualities c facts false false) a ∧ DirectIouQuote.Good a := by
  constructor
  · rw [conditions.1]
    unfold Exact Product
    decide
  · unfold DirectIouQuote.Good DirectIouQuote.Whole IouAmount.Normal StepNear.Normal
    decide

theorem capacity (cfg : Config) (n : Amount) :
    maxFlow cfg c facts n = .ok (amount 90,false) := by
  apply (DirectIouQuality.ordinary (.inl (by rfl))).mpr
  exact .inr ⟨by decide,IouAmountLaw.add_right cfg (amount 90),rfl⟩

theorem replay (cfg : Config) :
    reverse cfg c facts (amount 40) = .ok (send c a) ∧
    forward cfg c facts a (amount 55) = .ok (send c a) ∧
    validate cfg c facts (some a) (amount 55) = .ok (true,some (send c a)) :=
  round_trip charged.1 (conditions.2.1.trans conditions.1.symm) (by decide) rfl charged.2
    (by decide : 0 < IouAmount.signum (amount 90)) (by decide) (capacity cfg _) (capacity cfg _)

theorem limiting (cfg : Config) :
    let f := {facts with limit := amount 50}
    reverse cfg c f (amount 48) = .ok (send c a) ∧
      forward cfg c f a (amount 66) = .ok (send c a) := by
  let f := {facts with limit := amount 50}
  have flow (x : Amount) : maxFlow cfg c f x = .ok (amount 50,false) :=
    (DirectIouQuality.ordinary (.inl (by rfl))).mpr
      (.inr ⟨by decide,IouAmountLaw.add_right cfg (amount 50),rfl⟩)
  have exactProd (x y u v : Nat) (h : Product (amount x) (amount y) u v)
      (ok : DirectIouQuote.Whole (amount y)) (p : 0 < v) (flag : Bool) :=
    DirectIouExact.exact cfg h (Int.mul_nonneg (Int.ofNat_nonneg x) (by decide : 0 ≤ (10:Int)^14)) ok p flag
  have wf (n : Nat) (lo : 10 ≤ n) (hi : n < 100) : DirectIouQuote.Whole (amount n) := by
    refine ⟨.inr ?_,?_⟩ <;> simp [amount] <;> omega
  have p : 0 < IouAmount.signum (amount 50) := by decide
  have m : IouAmount.lt (amount 50) (amount 60) = true := by decide
  have first := exactProd 48 60 one 800000000 (by unfold Product;decide)
    (wf 60 (by decide) (by decide)) (by decide) true
  have last := exactProd 66 60 one 1100000000 (by unfold Product;decide)
    (wf 60 (by decide) (by decide)) (by decide) false
  have fee := exactProd 50 55 1100000000 one (by unfold Product;decide) charged.2.1 (by decide) true
  have get := exactProd 50 40 800000000 one (by unfold Product;decide) charged.2.2.2 (by decide) false
  refine ⟨(DirectIouRun.start (flow _)).mpr (.inr
      ⟨p,a,⟨rfl,_,first,fee,.inr ⟨m,rfl,get⟩⟩,rfl⟩),?_⟩
  rw [DirectIouRun.proceed (flow _),DirectIouRun.visit]
  exact .inr ⟨p,a,a,⟨rfl,_,last,get,.inr ⟨m,rfl,fee⟩⟩,DirectIouCache.steady _ _,rfl⟩

end XRPL.DirectIouExample
