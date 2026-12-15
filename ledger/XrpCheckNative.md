# XRP endpoint comparison

The [offline runner](xrpcheck-test/xrpcheck_native.py) compares [XrpEndpoint](proofs/XrpEndpoint.lean) and [XrpEndpointLiquid](proofs/XrpEndpointLiquid.lean) with the pinned release. Across **21,784 synthetic cases**, the [Lean fixture](xrpcheck-test/XrpCheckFixture.lean) and [C++ adapter](xrpcheck-test/xrpcheck.cpp.in) agreed at both `-O0` and `-O2`. The [log](evidence/xrpcheck.log) includes input and output hashes, counts and 17 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| Construction | 6,144 | Account presence, position, freeze, loop detection, updated seen sets and reserve adjustment |
| Freeze | 4,096 | Account order, destination and line presence, side-specific freeze, deep freeze, LP token amendment, pool lookup and authorization |
| Liquid balance | 6,720 | Pseudo-accounts, sponsored and sponsoring counts, clamps, reserve and balance |
| Movement | 4,760 | 1,680 reverse calls, 1,400 forward calls and 1,680 validations |
| Equality | 64 | Payment versus crossing, account, position and payment-specific equality |

## What matched

The [factory](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/XRPEndpointStep.cpp#L393-L414) accepted 288 endpoint constructions. In 64 it applied a one-owner reserve reduction. The fixture compares both directed accounts and measures the adjustment through a balance probe with one owner and a unit increment. It exercises [both endpoint classes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/XRPEndpointStep.cpp#L166-L240), the [admission checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/XRPEndpointStep.cpp#L335-L374), [equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/XRPEndpointStep.cpp#L244-L249) and the [payment test helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/XRPEndpointStep.cpp#L378-L389).

The [freeze helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StepChecks.h#L18-L67) ran on every combination of its eleven Boolean observations for both account orderings. It returned success 1,620 times, a line error 2,404 times and an internal error 72 times. The adapter uses the release [freeze flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L143-L171), [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383) and [crossing mode](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L41).

The balance tests execute [owner counting](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/OwnerCounts.h#L14-L68), [count adjustment and sponsorship](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/AccountRootHelpers.cpp#L54-L121), [reserve calculation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Fees.h#L105-L109) and [xrpLiquid](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/AccountRootHelpers.cpp#L268-L298). The cases include both signed adjustment extremes and saturated unsigned counts. A positive balance remained in 1,835 cases.

The [movement and validation methods](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/XRPEndpointStep.cpp#L258-L333) receive a supplied send outcome and a post-reserve balance. The fixture compares outgoing account arguments, requested debit, returned amount pair and resulting cache. Where a prior cache is needed, it first performs a successful reverse call. The 1,540 unsuccessful sends preserve the old cache. Validation accepted 1,080 calls, including 920 with an input different from the cached amount. In this method the mismatch is logged. A missing cache or insufficient first-step balance causes failure.

## Assumptions

The runner pins eight files. The adapter supplies ledger rows, flags, hook outputs, AMM lookup and LP token freeze observations. Amounts are integer drops and reserve products fit the tested representation. The comparison exercises the release endpoint classes directly against a reduced base-step interface. Account sends record arguments and return a typed outcome without modifying balances. Synthetic combinations need not be reachable on a live ledger. This finite replay does not prove equivalence of production hooks, account transfers, decimal accounting or persistence.

## Negative controls

Each temporary build changes one branch or calculation. The runner requires its exact discrepancy count.

| Change | Results changed |
|---|---:|
| Reverse the seen-set index | 432 |
| Bypass seen-set insertion and loop checks | 576 |
| Allow an intermediate XRP endpoint | 384 |
| Skip the missing trust line adjustment | 36 |
| Skip the missing token adjustment | 28 |
| Reverse the normal freeze side | 188 |
| Ignore deep freeze | 660 |
| Disable the LP token branch | 364 |
| Charge pseudo-account reserves | 1,407 |
| Ignore sponsorship of the account | 186 |
| Ignore sponsored objects | 85 |
| Ignore the owner adjustment | 287 |
| Remove the reverse balance limit | 384 |
| Remove the forward balance limit | 320 |
| Check the balance even on receipt | 320 |
| Reject every cache mismatch | 920 |
| Ignore the endpoint position | 8 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 xrpcheck-test/xrpcheck_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
