# MPT endpoint comparison

The [offline runner](mptcheck-test/mptcheck_native.py) compared [MptEndpoint](proofs/MptEndpoint.lean) with the pinned [MPT endpoint classes and factory](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L37-L972). Across **42,496 synthetic cases** the [Lean fixture](mptcheck-test/MptCheckFixture.lean) and [C++ adapter](mptcheck-test/mptcheck.cpp.in) agreed at both `-O0` and `-O2`. The [log](evidence/mptcheck.log) includes case and result hashes, outcome counts and 20 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| Shape | 12,288 | Endpoint accounts, position, prior direct or book step, mode and seen sets |
| Locks | 1,024 | Missing source, global, individual and vault restrictions |
| Policy | 2,880 | Authorization, direct holder transfer, trade and dry source |
| Quality | 3,360 | Maximum flow, debt direction, previous line quality, transfer rate and upper-bound arguments |
| Cache adjustment | 1,248 | Old and proposed input, moved quantity, output, direction and width observation |
| Movement | 18,816 | Reverse, forward and validation passes with rates and amounts near integral limits |
| Send and creation | 2,880 | Last-step token creation, send result, attempted amount and resulting cache |

## What matched

The [common checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L852-L936) and [payment and crossing policies](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L339-L410) yielded 2,336 successful constructions. The comparison includes both updated seen sets after a failed check. Synthetic authorization, trade and transfer codes differ so the test detects a change to rejection order.

The [maximum and debt functions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L463-L502) and [quality functions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L767-L850) received separate observations for issuer funds, the issuance maximum and preceding step direction in each pass. The forward direction differed from the reverse one in 1,344 quality cases. The upper-bound comparison records both quantities passed to `getRate` in order. Encoding the packed rate is outside the adapter.

The replay compared 7,680 [reverse calls](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L504-L566), 6,336 [forward calls](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L614-L714) and 7,680 [validations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L716-L764), including 1,105 positive validations. It checked the returned amounts, attempted [token creation and send](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L412-L459), resulting code and cache contents. It separately tested [cache limiting](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/MPTEndpointStep.cpp#L572-L612) with independently varied moved quantities and outputs.

## Assumptions

The runner pins six files. It uses the release [token ceiling](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L300), [parity constant](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L81), [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383), [crossing mode](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L41), [exact amount comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L561-L565) and [ratio helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/MPTAmount.h#L154-L189). The helpers use the compiler's signed `__int128` for intermediate products and a cast after the release range check. The largest nonnegative product is below 2⁹⁵. All requested quantities and cached amounts are nonnegative signed 64-bit units. The funds observation may be negative.

A derived probe initializes and reads the protected cache. Ledger reads, authorization, freezes, rates, the result of comparing a `Number` quotient with 1.01, token creation and sends are supplied observations. No token balances are written. The fixture disables diagnostic assertions and includes fallback branches marked unreachable, missing data, and synthetic caches that need not be reachable in a real strand. It supplies MPT book outputs and exercises ordinary returns without exceptions from ledger helpers. This finite replay does not establish equivalence of the external observations, decimal division, packed quality conversion or ledger effects.

## Negative controls

Each temporary build changes one branch or calculation. The runner checks the exact number of resulting disagreements.

| Change | Results changed |
|---|---:|
| Permit a missing source | 512 |
| Apply the lock check on a sole endpoint | 112 |
| Ignore the pseudo-account lock | 80 |
| Permit a different preceding book output | 480 |
| Use the first seen set for the last step | 3,512 |
| Skip source authorization | 384 |
| Assume trade permission | 192 |
| Assume direct transfer permission | 48 |
| Allow zero funds | 132 |
| Force the payment policy | 1,468 |
| Use observed funds instead of the issuance maximum | 1,560 |
| Ignore cached debt direction | 1,344 |
| Ignore the preceding line rate | 1,182 |
| Replace the transfer rate with parity | 3,588 |
| Round the reverse charge down | 785 |
| Round the forward delivery up | 772 |
| Apply the wide-change check to a one-unit difference | 422 |
| Always replace the cached output | 1,488 |
| Skip crossing token creation | 1,152 |
| Skip validation of the charged input | 482 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__int128`.

```sh
python3 mptcheck-test/mptcheck_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
