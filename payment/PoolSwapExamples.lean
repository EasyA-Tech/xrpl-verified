import PoolSwapReturn

namespace XRPL.PoolSwapExamples
open PoolSwap PoolSwapFee PoolSwapReturn
open PoolSwapExact (weight)
open IouAmount (Scale)

local instance (s : Scale) (a b x t : Nat) :
    Decidable (PoolSwapForward.Rounded s a b x t) := by
  unfold PoolSwapForward.Rounded
  dsimp only
  infer_instance

local instance (s : Scale) (a b y t : Nat) :
    Decidable (PoolSwapReverse.Rounded s a b y t) := by
  unfold PoolSwapReverse.Rounded
  dsimp only [PoolSwapRound.Precise]
  infer_instance

set_option maxHeartbeats 2000000 in
theorem charged (s : Scale) :
    inUnits s .xrp .mpt 1000 1000 100 1000 = some 90 ∧
    inUnits s .mpt .xrp 910 1100 90 1000 = some 98 ∧
    outUnits s .mpt .xrp 910 1100 98 1000 = some 90 ∧
    PoolSwapForward.Rounded s 1000 1000 100 1000 ∧
    PoolSwapForward.Rounded s 910 1100 90 1000 ∧
    PoolSwapReverse.Rounded s 910 1100 98 1000 := by
  cases s <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem free (s : Scale) :
    inUnits s .xrp .mpt 1000 1000 250 0 = some 200 ∧
    inUnits s .mpt .xrp 800 1250 200 0 = some 250 ∧
    outUnits s .mpt .xrp 800 1250 250 0 = some 200 ∧
    PoolSwapForward.Rounded s 1000 1000 250 0 ∧
    PoolSwapForward.Rounded s 800 1250 200 0 ∧
    PoolSwapReverse.Rounded s 800 1250 250 0 := by
  cases s <;> decide +kernel

end XRPL.PoolSwapExamples
