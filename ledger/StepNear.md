# IOU tolerance in forward cache validation

This proof covers the signed IOU comparison in [PaySteps.cpp lines 35–55](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/PaySteps.cpp#L35-L55) at XRPLF/rippled 3.5.0. The normal nonzero mantissa has magnitude from 10¹⁵ to 10¹⁶−1 and exponent from −96 to 80. The normalized zero uses exponent −100. [IOUAmount.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/IOUAmount.h#L14-L31) and its [zero assignment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/IOUAmount.h#L110-L118) supply these conventions. The theorems also allow bounded, unnormalized inputs, including default zero with exponent 0.

## Exact criterion

[StepNear](proofs/StepNear.lean) checks the exponent gap first. A gap above 1 always fails. Otherwise an **actual** exponent below −20 always passes. The theorem `asymmetric` gives a normalized pair where swapping the inputs changes the decision. For the remaining cases, divide the mantissa with the lower exponent by 10, truncating toward zero. Keep both unchanged for equal exponents. Equal aligned integers pass before any floating division.

Let the aligned integers be a, b. Write D = |a − b| and M = max(|a|, |b|). For an exponent gap at most 1 and actual exponent at least −20, `sharp` proves that the exact decision is

- 1000D ≤ M, or
- 1000D = M + 1 and 1192M ≥ 2⁶³.

The second condition matters. The checked example `one_extra` accepts mantissas 9999999999999999 and 9989999999999999 at exponent 0. Decreasing the second mantissa by 1 makes this comparison fail. `opposite` rejects unequal aligned values straddling zero outside the tiny branch.

## Rounding argument

[StepNearGrid](proofs/StepNearGrid.lean) represents every finite nonnegative binary64 value in units of 2⁻¹⁰⁷⁴. It includes subnormals, zero, adjacent exponent ranges, and even-significand ties. `choose_nearest` proves a rounded choice against *all* valid words. `midpoint` derives the cutoff at adjacent words and `unique_between` forces agreement for any nearest-even result.

[StepNearBinary](proofs/StepNearBinary.lean) constructs an adjacent bracket using the base-two logarithm and integer division. `nearest` and `unique` cover n/d for n ≤ 2⁵⁵ and any positive integer d. `conversion` derives integer casts at spacings 1, 2 and 4, including the signed difference of opposite large mantissas. `literal` and `tolerance_encoding` identify the rounded 1/1000 as 0x3f50624dd2f1a9fc. The successor midpoint is 9223372036854777 / 2⁶³. A tie goes to the literal because its significand is even. `compare_iff` turns the rounded quotient test into an integer inequality. [StepNear](proofs/StepNear.lean) then proves cast integrality, the bounds needed to avoid signed overflow and zero division on the ratio branch, and `normalized`, which equates the executable decision with the rounded comparison.

[StepNearCache](proofs/StepNearCache.lean) supplies the [XRP and MPT equality overloads](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L558-L570) on nonnegative integers and [BookStep validFwd](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1605-L1642) on given cache observations. A missing prior cache or a FlowException reports false with zero. A comparison failure reports the newly computed output. `integral` proves agreement with [StepCache.check](proofs/StepCache.lean) for every pair of integral kinds. `mixed` gives the sharp criterion when the input is XRP and output is IOU.

## Offline differential check

Run `python3 near-test/near_native.py` from the package with Lean 4.19.0 and a C++20 compiler supporting 128-bit integers. The [driver](near-test/near_native.py) verifies SHA-256 pins for the two release files before extracting the unchanged comparison and accessors into a [minimal adapter](near-test/near.cpp.in). [NearFixture](near-test/NearFixture.lean) compares the integer and rounded definitions and exports the decision and three bit patterns. The [recorded run](evidence/near.log) covers 11,313 distinct signed cases, 5,524 passing decisions and 10,859 ratio branches with matching numerator, denominator and quotient bits. Independent C++ probes compute the three patterns alongside the extracted routine. All eight altered controls changed at least one decision. The exact-decimal control differed in 11 cases.

The formal comparison assumes binary64 round-to-nearest with even ties for the literal, integer conversions and division. The driver checks the platform format, literal bits and rounding mode on its build. The proof makes no claim about compiler lowering, other rounding modes, the input constructors, other floating arithmetic or the computation of a new IOU cache by the surrounding payment engine. The differential checks exercise a finite set of observations.
