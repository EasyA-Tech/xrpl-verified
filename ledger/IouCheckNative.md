# Issued-currency arithmetic comparison

The [offline runner](ioucheck-test/ioucheck_native.py) compared [IouAmount](proofs/IouAmount.lean) with the pinned C++ implementation. The [Lean fixture](ioucheck-test/IouCheckFixture.lean) and [C++ adapter](ioucheck-test/ioucheck.cpp.in) agreed for **54,368 cases** at both `-O0` and `-O2`. Each case checks exact signed mantissa and exponent, comparison results or an exception category. The [log](evidence/ioucheck.log) includes case and result hashes, outcome counts and 12 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| Construction | 8,880 | Signed input up to 2⁶³−1 in magnitude, exponents from −500 to 500, decimal ties, carry, overflow and underflow |
| Arithmetic | 17,328 | Addition, subtraction, negation, equality, ordering and signs |
| Alignment | 11,264 | Exponent gaps, opposite signs, guard and sticky digits |
| Ratio | 10,368 | Zero divisors, exact products, remainders, 32-bit factor extremes, both terminal rounding directions |
| Generated samples | 4,608 | Reproducible additions, subtractions and ratios |
| Boundary sums | 1,920 | Intermediate values near the signed 64-bit limit and a power of ten |

## Profiles and observations

Every input runs under all sixteen combinations of [mantissa scale](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/Number.h#L136-L152) and [rounding mode](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/Number.h#L537). Distinct results occurred on 1,769 operation and operand combinations. Holding the rounding mode fixed, 350 distinct cases changed from Small to LargeLegacy, zero from LargeLegacy to Large320 and 375 from Large320 to Large330. The equal results for the middle pair give no general equivalence guarantee.

For example, subtracting 10⁻⁸¹ from 1,000,000,000,000,000 in toward-zero mode yielded 1,000,000,000,000,000 on Large320 and 999,999,999,999,999.9 on Large330. Both executable models reproduced the change. The sample set also includes 3,472 overflow results and 1,152 zero-divisor errors.

## Source and assumptions

The runner pins five files. It uses the release [construction and addition methods](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/IOUAmount.cpp#L22-L84), [operators](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/IOUAmount.h#L99-L175), [ratio routine](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/IOUAmount.cpp#L92-L218), [range constants](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L61-L68) and the underlying [Number range conversion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/Number.h#L844-L879), [rounding](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/basics/Number.cpp#L508-L690), [normalization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/basics/Number.cpp#L750-L903) and [addition](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/basics/Number.cpp#L920-L1129). The ratio routine uses compiler `__uint128_t` with a cast for the final conversion. Intermediate products and scaled remainders fit this unsigned width on these canonical operands. The adapter supplies Boost-style derived operators, the zero tag, throwing and assertion helpers. Assertions are active.

The replay compares observable arithmetic on the tested inputs. It does not prove equivalence for every operand, establish which profile a ledger selects, or exercise IOU wire parsing, path execution, thread scheduling or storage.

## Negative controls

Each temporary build changes one branch or calculation. The runner requires the exact discrepancy count.

| Change | Results changed |
|---|---:|
| Reject an exponent at the upper bound | 9,312 |
| Flush an exponent at the lower bound | 6,565 |
| Reverse the comparison | 5,472 |
| Add instead of subtracting | 6,679 |
| Round ties up | 172 |
| Round upward mode toward zero | 3,696 |
| Reject division by one | 2,304 |
| Omit growth before recovering the remainder | 3,456 |
| Ignore a remainder introduced by shrinking | 128 |
| Omit positive upward adjustment | 1,600 |
| Omit negative downward adjustment | 1,728 |
| Keep zero for a tiny positive remainder | 208 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__uint128_t`.

```sh
python3 ioucheck-test/ioucheck_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
