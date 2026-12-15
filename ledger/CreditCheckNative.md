# Direct issued-currency execution comparison

The [offline runner](creditcheck-test/creditcheck_native.py) compared [DirectIou](proofs/DirectIou.lean), [IouAmount](proofs/IouAmount.lean) and [StepNear](proofs/StepNear.lean) with the pinned C++ methods. The [Lean fixture](creditcheck-test/CreditCheckFixture.lean) and [C++ adapter](creditcheck-test/creditcheck.cpp.in) agreed for **31,209 synthetic cases** at both `-O0` and `-O2`. The [log](evidence/creditcheck.log) includes case and result hashes, outcome counts and 17 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| Rates | 5,760 | Line side, missing and zero qualities, prior step, crossing, capacity, cached debt and upper-bound arguments |
| Cache limiting | 2,304 | Absolute and binary64 relative thresholds, exponent changes, zero prior input, independently varying output and moved quantities |
| Movement | 20,625 | Signed balances, limits, dry cases, clipping, issuer and send amount |
| Decimal | 2,304 | Four scales and four rounding modes, charges and deliveries, exponent bounds and cancellation |
| Tolerance | 216 | Validation near 0.1%, adjacent exponents, tiny amounts and mantissas above 2⁵³ |

## What matched

The runner exercised the [quality and crossing overrides](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L343-L417), [capacity and direction methods](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L478-L502) and [rate selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L738-L821). The forward debt direction differed from the reverse one in 1,920 rate cases. The quality comparison preserves the ordered pair of numerator and denominator supplied to `getRate`.

The tests included 8,268 [reverse passes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L503-L573), 6,393 [forward passes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L617-L685) and 8,484 [validations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L686-L736), with 1,393 validations returning true. They check the returned pair or validation output, the [limited cache](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L575-L615), the sent quantity and the selected issuer. The harness uses the release [near-equality test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/PaySteps.cpp#L35-L55). It recorded 440 arithmetic overflows and 13,780 send attempts. In 3,192 attempts the helper returned a nonzero code. These call sites discard that result.

## Assumptions

The runner pins nine files. It uses [the release Number implementation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/basics/Number.cpp#L29-L1129), [IOU conversion and ratio routines](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/IOUAmount.cpp#L22-L218), [step directions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L38-L53) and [rate parity](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L81). All IOU inputs are canonical. Compiler unsigned 128-bit arithmetic and a final cast replace Boost arithmetic in the ratio routine. C++ binary64 operations use the default floating-point environment.

The adapter supplies signed balances, credit limits, prior step direction and rates, trust-line fields and send outcomes. A derived probe seeds and reads protected cache fields. Diagnostic step assertions are disabled to include synthetic cases beyond normal call conditions. Arithmetic assertions remain active. For an overflow, the result compares the exception category only. The comparison excludes the internals of send and lookup helpers, packed rate conversion, other exceptions and ledger mutations. It is finite evidence of agreement with those inputs.

## Negative controls

Each temporary build changes one branch or calculation. The runner requires the exact disagreement count.

| Change | Results changed |
|---|---:|
| Reverse the incoming line side | 4,044 |
| Reverse the outgoing line side | 1,416 |
| Ignore all line qualities | 3,428 |
| Apply ordinary payment capacity at a last crossing step | 4,075 |
| Treat a zero balance as redeeming | 3,576 |
| Ignore the cached debt direction | 1,920 |
| Always set the issuer rate to parity | 6,592 |
| Ignore the previous line rate | 2,624 |
| Lift the final incoming-rate cap | 1,616 |
| Round the reverse quantity down | 372 |
| Round the forward quantity up | 792 |
| Include a change of exactly 10⁻⁹ | 32 |
| Raise the relative cache threshold to 1.02 | 320 |
| Always replace the cached output | 427 |
| Ignore the cached input during validation | 248 |
| Double the near-equality tolerance | 18 |
| Skip the tolerance test at exponent −20 | 9 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__uint128_t`.

```sh
python3 creditcheck-test/creditcheck_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
