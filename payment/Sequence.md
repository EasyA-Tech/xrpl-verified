# Exact-input swaps on the XRP Ledger

For the specified domain, Lean proves that any finite sequence of exact-input swaps in either direction leaves both reserves positive and cannot decrease their product. If any trade charges a positive fee, the final product is strictly larger. The proof uses the executable decimal quote function without assuming the direction of any intermediate rounding step.


## What this means

A pool starts with reserves A and B. A swap credits the pool with X units of the first asset and removes the Y units of the second asset returned by the exact-input quote. The proof gives Y < B and A × B ≤ (A + X) × (B − Y). A positive fee makes the inequality strict. If an immediate reverse swap spends all Y and returns Z, then Z ≤ X. Charging a fee on either leg implies Z < X.

The sequence result is stronger than the two-quote statement. After any finite number of such swaps, if reserve B is back to its starting value, reserve A must be at least its starting value. If neither reserve has increased, both are exactly unchanged and all fee rates in the sequence were zero. The converse does not follow. A zero-fee swap can still increase the product through rounding.

## Scope

* The reference is [rippled 3.5.0, swapAssetIn](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/AMMHelpers.h#L395-L426). The theorem concerns [PoolSwap.inUnits](PoolSwap.lean) in the Lean model. Each successful quote uses one of the two modeled large320 and large330 decimal scales. The sequence permits switching between those scales. No particular deployment is assumed.
* The intended assets use integral XRP drops and MPT units. Inputs and initial reserves are positive, with fees of 0–1,000 in units of 1/100,000. A zero-output quote is included in the arithmetic theorem. Whether a transaction accepts it is separate.
* On each leg, A × B and X × (100,000 − fee) must each be strictly below 10^18 in raw units. These are sufficient mathematical conditions and can exclude large pools. The immediate reversal theorem requires a positive first output. The general sequence has no fixed length.
* The sequence relation updates the modeled reserves by the full input and the quoted output. No external credits, transfer charges, liquidity changes or other effects are interleaved. The theorem does not establish that every ledger transition implements that relation. Exact-output arithmetic, IOUs, older scales, larger amounts, C++ equivalence and whole-ledger correctness remain outside this result.

## Inspect the proof

| File | Result |
|---|---|
| [PoolSwapCertified](PoolSwapCertified.lean) | `safe`, `invariant` and `roundtrip` use the raw executable exact-input result. A zero output satisfies the reserve inequality directly. |
| [PoolSwapSequence](PoolSwapSequence.lean) | `sequence`, `closed` and `withdrawals` establish the finite-trace properties by induction. The relation requires a successful quote on each step. |
| [PoolSwapSequenceExamples](PoolSwapSequenceExamples.lean) | Machine-checked witnesses exercise both directions, a change of scale, fees, an exact return and a zero output. |
| [Addition](PoolSwapDenominator.lean) and [division](PoolSwapDivision.lean) | Derive the addition and upward division bounds from the size limits. The underlying arithmetic proofs are included here. |
| [Magnitude](PoolDecimalMagnitude.lean) and [gap](PoolDecimalGap.lean) | The quotient is large enough relative to the output reserve to bound the relevant exponent difference by 16. |
| [Alignment](PoolDecimalAlign.lean) and [recovery](PoolDecimalRecovery.lean) | The 16 guard digits represent the aligned remainder exactly. The digit recovery loop preserves the scaled difference. |
| [Final rounding](PoolDecimalFinish.lean) and [subtraction](PoolDecimalMinus.lean) | Bound the final positive difference and its exponent. This discharges the remaining subtraction condition for positive output. |

