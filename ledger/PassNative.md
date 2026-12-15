# Reverse and forward book payments with integral amounts

The [runner](pass-test/pass_native.py) compares [Lean](pass-test/PassFixture.lean) with the pinned release through a [C++ adapter](pass-test/pass.cpp.in). All **15,100 synthetic inputs** agreed at both `-O0` and `-O2`. The [replay log](evidence/pass.log) includes counts, the SHA-256 digests of the inputs and results, and outcomes for 17 separate changes to the release code.

The comparison starts with a list of prepared offers. It checks how a single book step spends its input or supplies a requested output. There are 5,076 XRP to MPT comparisons, 5,108 MPT to XRP and 4,916 MPT to MPT. IOUs use different numerical representations and tolerances and lie outside this exercise.

## Results

| Release method | Cases | Checked behavior |
|---|---:|---|
| [revImp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1295-L1417) | 2,540 | Resetting the cache, exhausting available output, clipping the last offer, charging fees and returning totals |
| [fwdImp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1419-L1603) | 6,100 | Accumulating input and output, clipping input, comparing against the reverse cache, recomputing an offer at a reduced output and staging changes until arithmetic succeeds |
| [validFwd](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1605-L1642) | 6,460 | Handling an absent cache, checking both amounts exactly, reporting a recomputed output after a mismatch and returning zero after a flow exception |

The comparison uses [StepPass.run](proofs/StepPass.lean) and [StepCache.result and recheck](proofs/StepCache.lean). Across 14,206 inputs with at least one consumption, it checked 24,008 individual calls. Each record includes the offer identifier or its absence, both adjusted offer quantities, both adjusted step quantities and the owner charge. The fixture reverses Lean's accumulated lists to match call order. It also checks the final callback continuation flag, the skipped keys, the externally visible result or error, and the new cache. It checks totals against the sum of consumed step amounts on every normally returned reverse or forward call.

For the validation cases, 226 matched the prior cache, 5,381 failed and returned positive recomputed output, 789 failed with zero output, and 64 propagated arithmetic exceptions. There were 45 calls with no prior cache. The [release checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L561-L570) compare both integral types by equality. An uncaught multiplication error bypasses `StepCache.recheck` in the fixture because the release only catches `FlowException` here.

### Input coverage

| Group | Cases | Distinctions |
|---|---:|---|
| Limits | 2,656 | Zero, below, equal to and above a candidate quantity, with and without fees |
| Sequences | 1,512 | Multiple candidates, reordered and repeated amounts, keyless candidates, input limits and post-consumption status |
| Cache correction | 7,776 | Cached input above, below and at budget, cached output before and after clipping, prior consumption and fee rounding |
| Cache presence | 720 | Empty, matching and mismatched cache with empty and nonempty streams |
| Sums | 1,944 | Totals below, at and above the signed 64-bit maximum, both insertion orders |
| Arithmetic | 384 | Fee multiplication overflow in reductions and cache correction, repeated skipped offers and retained prefixes |
| Budget | 108 | Empty, single and 70-offer lists, counts below and at 1,000 and previously inactive steps |

The adapter recorded 252 skipped offers in 168 cases. Another 168 cases propagated arithmetic overflow. A checked sum raised a dry error that escaped the reverse or forward call in 656 cases. The final step was inactive in 72 cases, including 36 where the completed pass reached the count limit. These are observations of synthetic inputs. Their frequencies have no statistical interpretation for live transactions.

## What the comparison executes

The runner checks seven file digests. It inserts the pinned method bodies unchanged into the harness. It includes the [offer and step limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L693-L769), [tryConsumeOffer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1107-L1131), [sorted accumulation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1282-L1293) and all three methods in the table. The bodies use the [release pair representation and unit rate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L27-L81), [signed addition](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L16-L25), [checked XRP and MPT addition](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L511-L525), [exception conversion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L544-L554) and [dry error value](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L305). For [XRP](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/XRPAmount.h#L269-L291) and [MPT](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/MPTAmount.h#L154-L176) multiplication, the harness substitutes a compiler `__int128` scalar and a final cast for Boost's wide integer and its conversion method. The products in these nonnegative fixtures fit that representation. A sorted vector preserves duplicate amounts for accumulation. [StepTotal](proofs/StepTotal.lean) proves the corresponding sum and bound properties.

## Assumptions

* The harness supplies typed calls at the [forEachOffer callback](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1030-L1049). Stream filtering and the order of these prepared calls are inputs. The [separate iterator comparison](BookStepNative.md) exercises the upstream control flow. The harness models per-callback overflow by skipping an offer under `featureMPTokensV2` or propagating the exception otherwise. It checks the skipped identifiers and the removal set returned on normal reverse and forward calls.
* Underlying offer reductions use proportional scaling with an explicit rounding direction. Every input quantity and every successful adjusted quantity is a nonnegative integer below 2⁶³. The harness rejects negative remaining amounts. The cache correction cases ensure prior output never exceeds the cache when a downward adjustment is attempted. Exceptional cases deliberately supply bounded initial charges independently of fee rates to exercise failure during later reduction. Such observations can be unreachable in a live order stream.
* Consumption is observed as successful, with the supplied `fullyConsumed` value applying after adjustment. This comparison does not execute transfers, offer persistence, account creation, AMM invariants, or ledger changes. The stream supplies a cumulative count which may include work before a callback. A fixture projection also compares `offersUsed` and `inactive` against the [1,000-offer budget](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L61). No proof of equivalence for arbitrary C++ executions follows from finite replay.

## Negative controls

Each temporary variant changes one operation. The runner requires the recorded number of differences.

| Operation changed | Results changed |
|---|---:|
| Continue after a full, input-limited reverse fill | 270 |
| Continue after a full, input-limited forward fill | 1,142 |
| Ignore final consumption status going forward | 3,374 |
| Ignore final consumption status in a clipped reverse fill | 18 |
| Round net input up | 2,784 |
| Round the gross input for an output limit down | 336 |
| Round an MPT owner charge down on input clipping | 2,672 |
| Round an MPT owner charge down on output clipping | 272 |
| Round up the proportional output | 5,202 |
| Round down the proportional input | 1,043 |
| Suppress the cache correction | 291 |
| Require strictly lower input for cache correction | 147 |
| Ignore replayed input | 494 |
| Ignore replayed output | 989 |
| Return zero after a cache mismatch | 5,381 |
| Treat a checked addition failure as arithmetic overflow | 968 |
| Raise the count limit to 1,001 | 18 |

## Replay

From the package root run the following with Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__int128`.

```sh
python3 pass-test/pass_native.py
```

The default invocation checks the packaged source archive and compiles the proof imports into a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` for existing compiled imports. The `--lean` and `--cxx` flags select executables.
