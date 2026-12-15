# Open-ledger load scaling

[LoadCharge.lean](proofs/LoadCharge.lean) specializes the open-view threshold in [CommonClaim](CommonClaim.md) to the release's [scaleFeeLoad](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/server/LoadFeeTrack.cpp#L62-L85). It uses one snapshot of the three UInt32 load counters and the unlimited flag. The model assumes a nonnegative base fee representable in [signed 64-bit drops](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/XRPAmount.h#L25-L36).

## Decision and arithmetic

[LoadFeeTrack](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/server/LoadFeeTrack.h#L64-L86) takes the larger of the local and remote counters as the ordinary factor. The comparison rate is the larger of the remote and cluster counters. Unlimited mode substitutes the comparison rate only when the ordinary factor lies strictly between that rate and four times that rate. The proof models the multiplication in the upper threshold modulo 2³² under the release's unsigned 32-bit promotion assumptions. `reduced_unwrapped` derives the ordinary arithmetic version when the comparison rate is below 2³⁰. `fourfold` proves the discount is absent at or above the fourfold boundary.

The [divisor is 256](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/server/LoadFeeTrack.h#L117-L120). The [units overload](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Units.h#L471-L486) passes the scalar first. `mulDivU_exact` accounts for [both shortcuts and the general multiply-divide branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Units.h#L394-L436). `product_fits` proves the product fits UInt128. `scale_exact` characterizes the returned charge by the two floor inequalities and the signed range. `scale_overflow` proves the quotient overflows exactly when the product reaches 2⁷¹. The zero base returns zero.

For a structurally valid single-signed packet and a valid ordinary source, `loaded_iff` proves common open preclaim succeeds exactly when common closed preclaim succeeds and

`factor × base < (paid + 1) × 256`.

The fee cap makes this strict inequality sufficient to rule out overflow. `overflow_order` keeps an earlier failed gate ahead of an overflow, which otherwise follows the [preclaim exception path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L469-L479) to −193. `privilege` proves enabling unlimited mode cannot turn a common open success into a failure for fixed counters. `sample_floor` checks rounding, discount, equality at the fourfold boundary and a signed overflow.

The scope excludes sampling and mutation of live counters, concurrent view changes, transaction queue admission, fees for additional signers and equivalence of compiled arithmetic. Negative base fees lie outside the result's interpretation.

