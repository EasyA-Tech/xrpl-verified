# Checked integer arithmetic and reserves

[Arithmetic.lean](proofs/Arithmetic.lean) gives executable integer models and kernel-checked proofs for [XRPLF/rippled 3.5.0](https://github.com/XRPLF/rippled/tree/fc46e966d221aea0b78d9d3088c5c0be4151b79f). This file concerns the equations and guards as transcribed. There is no verified translation from C++ to Lean.

## Signed 64-bit operations

For each pair of signed 64-bit inputs, the modeled [checked arithmetic helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L12-L65) return the exact mathematical result if it belongs to [−2⁶³, 2⁶³ − 1]. Otherwise they return the empty option. `checkedAdd_exact`, `checkedSub_exact` and `checkedMul_exact` establish these statements. `add_sub_thresholds_safe` proves that comparison thresholds selected by short-circuit evaluation of addition and subtraction also fit in signed 64 bits. The multiplication guard requires a separate argument.

[The multiplication routine](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L46-L65) first handles zero. The four remaining cases use division truncating toward zero, modeled by `Int.tdiv`. With L = −2⁶³ and H = 2⁶³ − 1, the following tests each characterize rejection in the indicated case.

| Sign of a | Sign of b | Rejection test | Lean lemma |
| --- | --- | --- | --- |
| Positive | Positive | a > trunc(H / b) | `positive_positive` |
| Positive | Negative | b < trunc(L / a) | `positive_negative` |
| Negative | Positive | a < trunc(L / b) | `negative_positive` |
| Negative | Negative | b < trunc(H / a) | `negative_negative` |

`quotient_iff` reduces the comparisons to exact division on natural magnitudes. Those magnitudes are mathematical objects. The program does not need to negate the smallest signed input. `checkedMul_guard_safe` proves that every selected division has a nonzero denominator, avoids the unrepresentable L / −1 case and produces a representable quotient. `checkedMul_success` and `checkedMul_reject` specify both outcomes. The proof covers boundary values, including L × −1 in either operand order.

## Account reserve

[Fees::accountReserve](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Fees.h#L99-L109) computes the base reserve times the number of accounts, plus the increment times the number of owned objects. The base reserve here is the `reserve` field, distinct from the reference transaction fee. [XRPAmount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/XRPAmount.h#L25-L35) stores signed 64-bit drops. Both counts are unsigned 32-bit values.

For nonnegative base reserve and increment, `reserve_exact` proves that checking both multiplications and the addition succeeds exactly when the mathematical sum fits. `reserve_monotone` proves that increasing either count cannot decrease the mathematical reserve. `reserve_all_counts_iff` proves a sharp uniform bound across **every pair** of unsigned 32-bit counts.

> Both products and the sum fit for every pair of counts if and only if the base reserve plus the increment is at most 2,147,483,648 drops.

The extremal pair has both counts at 4,294,967,295. This is an arithmetic guarantee over the input types. It says nothing about whether those counts are reachable in a particular ledger, or which settings validators should choose. Larger coefficients may still fit for individual pairs of counts.

The model's empty option describes failure of a checked subexpression. [XRPAmount.h 70–80](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/XRPAmount.h#L70-L80) and [XRPAmount.cpp 12–52](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XRPAmount.cpp#L12-L52) determine how callers respond, including amendment-dependent behavior. The proofs do not cover exception propagation or legacy execution after a failed check.

## Counts and percentages

* `confine_exact` proves that the unsigned 32-bit sum and comparisons in [confineOwnerCount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/AccountRootHelpers.cpp#L48-L92) implement saturation of an unsigned count plus a signed 32-bit adjustment to [0, 2³² − 1]. This is a result about the arithmetic value on return. Logging, assertions, and which [reserve branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/AccountRootHelpers.cpp#L400-L414) invokes which adjustment remain outside this proof.
* `percentage64_exact` models [calculatePercent](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L156-L176) with modulo 2⁶⁴ after each unsigned operation. For positive totals through 2³² − 1 the result is the least integer at least 100 × min(count, total) / total, capped at 100. `percentage_no_wrap` extends the correspondence to any positive total satisfying 100 × min(count, total) + total < 2⁶⁴. Application to an actual call requires the relevant size and range assumptions.
