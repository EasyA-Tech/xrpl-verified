# MPT fee arithmetic comparison

The [offline runner](legacycheck-test/legacycheck_native.py) compared [LegacyMptNumber](proofs/LegacyMptNumber.lean) with release code in [Rate2.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Rate2.cpp#L12-L77) and [STAmount.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1219-L1322). The [Lean fixture](legacycheck-test/LegacyCheckFixture.lean) and [C++ adapter](legacycheck-test/legacycheck.cpp.in) agreed at `-O0` and `-O2` on **52,192 input profiles**, each exercising multiplication and division. The [log](evidence/legacycheck.log) pins the inputs, outputs, event counts and ten negative controls.

| Group | Cases | Inputs |
|---|---:|---|
| Small | 8,832 | Zero, 1 through 15, and neighbors of 100 and 1,000 |
| Decimal | 24,960 | Near 10¹⁵, 2⁵³, 10¹⁶, 10¹⁷ and 10¹⁸ |
| Bounds | 12,000 | Near the maximum raw amount, the signed product limit and the two high-bit thresholds of the scaled quotient |
| Generated | 6,400 | Reproducible integer recurrence with four amount ranges |

## Observations

Each amount and rate is paired with all 32 combinations of four Number mantissa scales, four rounding modes and a Boolean result for the MPTokensV2 lookup. Rates range from 10⁹ (parity) through 2³²−1. MPT inputs range from zero through 2⁶³−1. Profiles are independent synthetic inputs. A ledger's selection of a particular profile lies outside this comparison.

The 3,552 parity rows preserved both amounts. There were 3,926 product errors and 6,256 legacy division errors. The Number division branch returned a value on every tested input. Changing only the lookup result changed 13,639 quotient results, counting a change to or from an error. In total, 1,509 distinct amount and rate pairs differed across profiles. The runner counts each distinct pair once even if several changes affect it.

## Source and limits

The adapter includes pinned [canonicalization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L815-L870), [widened multiply and divide](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1180-L1195), [IOU construction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/IOUAmount.cpp#L22-L84) and [Number implementation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/basics/Number.cpp#L6-L1686), including integer conversion and rounding. It retains the parity shortcut, no-issue decimal rate, feature branch, guard resetting rounding mode, unsigned quotient check and legacy increment of five. Each C++ call checks that the previous rounding mode is restored. Successful amounts must be integral nonnegative MPTs. The fixture maps a C++ runtime error and a Lean absent result to −1, without distinguishing error text.

The runner verifies eleven source hashes. The adapter supplies only the asset shapes needed for an MPT numerator or multiplicand and no-issue rate, simplified field access and type predicates, throwing helpers, assertions and derived operators. The Boost unsigned 128-bit product uses compiler `__uint128_t` with widening before multiplication. This scope does not cover other asset pairings, transaction execution, feature selection, the full library build or equivalence for every operand.

## Negative controls

Each temporary build changes one calculation or branch. The runner checks the exact number of changed rows.

| Change | Results changed |
|---|---:|
| Omit the multiplication parity shortcut | 416 |
| Scale the rate by a further factor of 0.1 | 48,288 |
| Drop the multiplication factor | 46,940 |
| Drop the Number division divisor | 23,440 |
| Force Number division | 13,639 |
| Force toward-zero division rounding | 10,968 |
| Omit the legacy increment of five | 1,092 |
| Shift the division exponent by one | 17,856 |
| Round ties upward | 1,267 |
| Round upward mode toward zero | 9,365 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__uint128_t` and `std::format`.

```sh
python3 legacycheck-test/legacycheck_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
