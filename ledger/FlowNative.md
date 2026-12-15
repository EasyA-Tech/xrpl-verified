# Comparing the multi-strand payment loop

The [C++ adapter](flow-test/flow.cpp.in) runs the release [multi-strand flow method](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L642-L971) using observed single-strand responses. The [Lean fixture](flow-test/FlowFixture.lean) calls [FlowEngine.execute and FlowEngine.output](proofs/FlowEngine.lean). Both executions agreed on **14,813 synthetic cases** at each of `-O0` and `-O2`. The [evidence](evidence/flow.log) includes fixed SHA-256 digests of the inputs and results.

The comparison checks the return code, both reported amounts, the optional surviving sandbox identifier and the sorted unique set of offers marked for removal on failure. It also compares the number of passes, the cumulative offer count, the last working sandbox and every winning request in chronological order. Each winning request includes its pass number, starting view, strand index, multi-path flag, optional remaining input limit, output target and two filled amounts.

## Results

| Group | Cases | Main distinctions |
|---|---:|---|
| Completion | 6,480 | Payment, buy and sell modes, partial payment, fill-or-kill rules, absent, negative and zero send limits |
| Arbitration | 2,160 | Candidate order, unavailable bounds, quality equality, over-limit offers and inactive strands |
| Retries | 860 | Unusable first candidate, removals, re-ranking under the cleanup amendment and remaining budget |
| Cleanup | 3,136 | Repeated identifiers, expiration, missing rows, owner funds and authorization changes on both sides |
| Quality | 1,944 | Adjusted output target, rounded limits, strict distance boundary and missing upper bounds |
| Budgets | 77 | The 1,500-offer cutoff, the 999th completed pass and requests for another pass |
| Sums | 156 | Signed 64-bit maximum, exact fill and cumulative input overflow when spending is unrestricted |

Across the inputs there were 27,392 completed passes and 18,168 fills. Of the fills, 6,969 came from passes with multiple active paths and 480 used an adjusted output target. A total of 4,343 inputs selected a winner on more than one pass. The tests supplied per-strand offer counts, so the sum of 1,460,476 reported offers measures accounting inputs. It does not count actual ledger reads.

| Returned result | Cases |
|---|---:|
| `tesSUCCESS` | 8,826 |
| `tecPATH_PARTIAL` | 2,952 |
| `tecPATH_DRY` | 3,032 |
| `telFAILED_PROCESSING` | 3 |

Of the four cases completing 999 passes, three needed a further pass and returned the processing limit error. The remaining case finished successfully on pass 999. The offer count reached at least 1,500 in 617 cases. In 3,545 cases the returned removal set was nonempty. The set is compared even on success, before any caller decides what to expose.

## Source and assumptions

The [runner](flow-test/flow_native.py) verifies six source file hashes. It extracts the unchanged [flow result constructors](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L314-L351), [active-strand implementation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L513-L619), [prior-pass predicate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L471-L502) and payment loop. Both sides use positive raw quality words where smaller is better. The adapter includes [release comparisons](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L237-L265), the [quality tolerance test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/AMMHelpers.h#L132-L142), [crossing modes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L41), [checked integral step sums](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L511-L525), [signed addition](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L16-L25) and [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383).

* [FlowRound](proofs/FlowRound.lean) operates on non-null slots. The harness supplies a fixed upper bound or no bound per slot. A response can be dry, unsuccessful, successful, successful only on the first pass, or successful only on later passes. The same formula on each side bounds successful input by the remaining allowance and output by the requested amount. A supplied offer count and inactivity flag affect subsequent scheduling. The [single-strand replay](StrandNative.md) separately checks individual strand execution.
* The actual quality of a result is a supplied tag. The quality rate adapter treats it as an integer and compares relative distance by exact rational arithmetic at one part in ten million. A singleton can supply a nonconstant quality function with an integral rounded cap. The observed downward value is one unit lower, and the test toggles whether the default amount meets the target through the limit's parity. The singleton adapter uses the projected limit directly and assumes the separate within-distance exception does not override it. Production decimal pricing and AMM liquidity generation are outside this replay.
* [FlowCleanup](proofs/FlowCleanup.lean) handles each sorted, deduplicated pass set. The response generator marks overlapping keys. Base-view presence, expiration, owner funds and both LP token authorizations are deterministic observations derived from keys and view identifiers. A second lookup determines whether deletion occurs in the working view. An observed deletion changes the view identifier in order. These identifiers capture the ordering of operations without storing full ledger rows.
* [FlowFinish](proofs/FlowFinish.lean) distinguishes successful results, partial totals and errors with no retained sandbox. Tests cover all four endpoint combinations of XRP and MPT. A sorted vector preserves duplicate amounts in the C++ accumulators. Supplied candidate amounts are nonnegative and individually representable. The unrestricted input total can exceed the signed maximum, exercising the checked final sum. Overspending the remaining input or overdelivering output would violate the release assertion and is excluded.
* The harness does not issue transactions, update balances on a live ledger, model IOU normalization, or execute the outer payment transactor. The finite comparisons complement the Lean theorems and cannot establish equivalence on every execution.

## Negative controls

Each temporary variant changes one decision or operation in the extracted code. The replay requires the exact number of changed results.

| Change | Results changed |
|---|---:|
| Continue when no input remains | 1,440 |
| Permit a 1,000th completed round | 3 |
| Reverse the ranking order | 4,338 |
| Disable the singleton limit | 500 |
| Bypass the crossing upper-bound check | 720 |
| Reject quality equality | 194 |
| Disable relative tolerance | 276 |
| Permit a tolerance without a target change | 251 |
| Disable re-ranking on a failed offer | 81 |
| Permit a retry at the exact offer limit | 4 |
| Stop only after exceeding the offer limit | 98 |
| Discard the unvisited suffix after a fill | 4,492 |
| Requeue inactive winners | 6,976 |
| Always mark the offer removable on failure | 608 |
| Apply the prior-pass filter to the first pass | 972 |
| Skip deletions from the working view | 3,545 |
| Bypass the required-output test | 1,884 |
| Remove the corrected buy condition | 340 |
| Remove the corrected sell condition | 1,040 |
| Allow a zero-output partial payment | 2,984 |

## Replay

From the package root, with Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__int128`, run the following command.

```sh
python3 flow-test/flow_native.py
```

The default invocation checks the packaged source snapshot and compiles the fixture's proof imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` to read a pinned checkout or `--lean-path /path/to/modules` to use compiled imports. The options `--lean` and `--cxx` select executables.
