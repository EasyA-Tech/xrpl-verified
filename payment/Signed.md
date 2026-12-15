# Signed arithmetic in the compiled ledger helpers

Lean proves that four compiled wrappers for [checkedAdd and checkedSub](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L12-L42) implement their signed 64-bit contracts for every input pair under the included instruction semantics. This includes the minimum and maximum signed values, both overflow directions and zero.

| Exact mathematical result | Fit wrapper returns | Value wrapper returns |
|---|---:|---|
| −2^63 through 2^63 − 1 inclusive | 1 | The exact signed value |
| Outside that interval | 0 | 0 |

The [C++ wrappers](../ledger/machine/entry.cpp) choose zero as the fallback when the helper returns an empty optional. A fit flag of 1 distinguishes an exact zero from this fallback.

## Evidence

[PoolRVCalls.all](PoolRVCalls.lean) quantifies over every register file with register zero set to zero. The two arguments are read from registers 10 and 11. The program overwrites register 12 before reading it. No initialization of the remaining nonargument registers is required. The proof covers all 2^128 operand pairs by symbolic reasoning.

[PoolRVSigned](PoolRVSigned.lean) connects the mathematical specification to [the control-flow paths](PoolRVBranches.lean) and [signed limit comparisons](PoolRVLimits.lean). [PoolRV](PoolRV.lean) decodes the four complete instruction lists. [The image check](check_image.py) compares the lists with the 60 instruction words in the loadable segments of [the pinned ELF](../ledger/machine/entry.elf).

The result concerns four standalone functions compiled for RV64. It assumes the included instruction semantics, ELF extraction, calling convention and a return that observes register 10. It does not establish whole-program equivalence, effective amendment settings, correctness of every caller or the behavior of another binary. The earlier [balance proofs](Balances.md) describe the narrower conditions needed to apply these functions to a payment series.

