import IouAmountExact

/-! Kernel reductions at decimal ties, underflow, ratio remainders and the
change in the subtraction profile. -/
namespace XRPL.IouAmountExample
open IouAmount

def nearest : Config := ⟨.large330,.nearest⟩
def one : Amount := ⟨10^15,-15⟩

def result : Except Error Amount → Error ⊕ Amount
  | .ok x => .inr x
  | .error e => .inl e

theorem ties :
    result (make nearest 10000000000000005 (-16)) = .inr one ∧
    result (make nearest 10000000000000015 (-16)) = .inr ⟨1000000000000002,-15⟩ := by
  decide +kernel

theorem carry_overflow :
    result (make nearest 99999999999999995 79) = .inl .overflow ∧
    result (make nearest (-99999999999999995) 78) = .inr ⟨-(10^15),80⟩ := by
  decide +kernel

theorem tiny :
    result (mulRatio nearest minPositive 1 2 true) = .inr zero ∧
    result (mulRatio nearest minPositive 1 3 true) = .inr minPositive ∧
    result (mulRatio nearest minPositive 1 3 false) = .inr zero ∧
    result (mulRatio nearest (neg minPositive) 1 3 false) = .inr (neg minPositive) := by
  decide +kernel

theorem terminal :
    result (mulRatio nearest one 2 3 false) = .inr ⟨6666666666666667,-16⟩ ∧
    result (mulRatio nearest one 2 3 true) = .inr ⟨6666666666666668,-16⟩ := by
  decide +kernel

theorem alignment :
    result (sub ⟨.large320,.towardZero⟩ ⟨10^15,0⟩ minPositive) = .inr ⟨10^15,0⟩ ∧
    result (sub ⟨.large330,.towardZero⟩ ⟨10^15,0⟩ minPositive) = .inr ⟨9999999999999999,-1⟩ := by
  decide +kernel

end XRPL.IouAmountExample
