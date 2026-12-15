# Comparing OfferCreate crossing decisions with the release method

The [offline runner](crossing-test/crossing_native.py) compared **7,091 synthetic inputs** against [Crossing.run and Crossing.drops](proofs/Crossing.lean). The C++ and Lean output streams agreed exactly at both `-O0` and `-O2`. The [report](evidence/crossing.log) includes the input and output digests, groups, result codes, removal counts and control results.

**The comparison covers the code surrounding the payment engine.** It runs the pinned [OfferCreate::flowCross](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L399-L668) with a supplied engine reply or exception. Its [C++ adapter](crossing-test/crossing.cpp.in) and [Lean fixture](crossing-test/CrossingFixture.lean) receive the same post-tick amounts, funding, rate and arithmetic observations. Neither fixture computes liquidity, routes a payment or submits a transaction.

## What matched

The method called the engine in 6,755 cases and returned before calling it in 336 cases. It issued 4,559 buy requests and 2,196 sell requests. In 4,963 requests it added an XRP intermediate path alongside the default path. The comparison includes each request's source, destination, domain, delivery amount, crossing mode, path choices, partial-payment setting, owner-pays setting, threshold quality and maximum send amount. It checks the asset, mantissa, sign and exponent of both returned amounts.

| Group | Cases | Coverage |
|---|---:|---|
| Policy | 1,280 | All combinations of passive, sell and fill-or-kill, two independent amendment switches, optional domain and ordered asset pairs |
| Funding | 720 | Starting and final balances including zero and negative observations, the MPT issuer exception, and balance limits around the offered and gross quantities |
| Threshold | 512 | Gross and composed quality overflows, zero and nonzero quality, passive decrement, MPT and ordinary issued-currency fallbacks |
| Residual | 2,160 | Engine success and failure, gross and net sold inputs, bought outputs, exact depletion and clamping |
| Stale offers | 1,979 | Two entries with every pair of independent primary and cancellation outcomes on success and error replies, plus three entries with all ordinary outcomes |
| Exceptions | 440 | Eleven injected helper failures, including cases where execution never reaches the selected failure |

The [source setup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L408-L524) checks funding and computes a fee-adjusted price before limiting the send amount. The [request](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L525-L579) uses the default path, enables partial payment unless fill-or-kill is set, and allows a larger delivery for sells. The [residual calculation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L590-L667) uses the original quality. Across all returned results, 3,289 pairs retained the input quantities, 568 were both zero and 3,234 had another pair of quantities.

The engine supplied 2,225 non-success replies. When cleanup completes normally after such a reply, the method returns success with the original pair. Direct method results across all cases were 5,563 successes, 128 unfunded offers and 1,400 internal errors. These are crossing-stage outcomes. The [placement decision](OfferPlacement.md) runs additional checks.

## Primary and cancellation sandboxes

The [stale-offer loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L581-L588) runs before the reply status check. For each target it looks in the primary sandbox, then in the cancellation sandbox. Each lookup can miss, find an offer or throw. A deletion that returns an error still permits the next lookup. A thrown lookup or deletion ends processing. The fixture records the original target list, the ordered attempted deletions and their status, and the separate lists of successful deletions. The two successful lists differed in **3,444 cases**.

| Observed deletion | Primary | Cancellation |
|---|---:|---:|
| Success | 3,549 | 3,733 |
| Returned error | 1,389 | 933 |
| Threw | 340 | 204 |

A thrown deletion uses the fixture marker 999. An absent entry or a thrown lookup contributes no deletion attempt. The sandbox observations cover the calls and their supplied outcomes. Ledger directory editing and the eventual outer commit are outside this comparison.

## Source and arithmetic assumptions

The runner checks SHA-256 digests for seven source files before inserting the method, [flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L95-L101), [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383), [parity](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L80-L81), [amount limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L61-L69), [MPT limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L300), [Quality::operator++](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Quality.cpp#L25-L31) and [STAmount::clear](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L592-L600).

* The adapter disables assertion bodies following the [release assertion convention](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/beast/utility/instrumentation.h#L40-L56). Forty cases exercise the legacy unsigned decrement of a zero passive quality. Some synthetic buy outputs exceed the requested amount to exercise the clamp after the debug assertion. These are branch tests and make no claim of reachability.
* The quantities entering the method are 200 input units and 100 output units. The fixtures implement signed comparisons and subtraction for the selected integer quantities with a common exponent. They use small numeric asset, account, domain and entry identifiers. Clearing an ordinary issued amount gives exponent −100, while clearing an integral amount gives exponent zero.
* The fixtures supply quality, transfer rate, gross, fee composition and net-amount outcomes. The rate conversion returns a token carrying the packed word. Synthetic sell scaling divides the residual input by two with truncation, and buy scaling doubles the residual output. The adapter checks the rate, target asset and rounding direction at those calls. This tests argument selection and residual propagation. It does not establish the production arithmetic, canonical amount encoding or a complete C++ refinement.

## Controls and replay

Each temporary control changes one operation and must produce its recorded number of mismatches.

| Change | Rows changed |
|---|---:|
| Omit the MPT issuer funding exception | 32 |
| Disable MPT overflow recovery | 92 |
| Disable ordinary issued-currency overflow recovery | 92 |
| Skip the passive adjustment | 776 |
| Skip the balance cap | 368 |
| Remove the optional XRP path | 4,963 |
| Always allow partial payment | 640 |
| Use the full MPT maximum for sell delivery | 870 |
| Omit cancellation-sandbox removals | 3,686 |
| Restrict removal to successful engine replies | 2,224 |
| Subtract the gross sell input | 326 |
| Omit the buy-side output subtraction | 2,398 |
| Return the engine code directly | 1,681 |

From the package root, run with Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 crossing-test/crossing_native.py
```

The default command uses the packaged source archive and builds the proof imports in a temporary directory with zero trust and warnings treated as errors. Use `--lean-path /path/to/compiled/modules` to reuse imports or `--release /path/to/rippled` for the pinned checkout. The `--lean` and `--cxx` options select executables.
