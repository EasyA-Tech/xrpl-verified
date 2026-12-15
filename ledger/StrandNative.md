# Single-strand payments and strand selection

The [offline comparison](strand-test/strand_native.py) ran **16,688 synthetic cases** against a [Lean fixture](strand-test/StrandFixture.lean) at `-O0` and `-O2`. All outputs agreed. The [recorded results](evidence/strand.log) include input and output digests, event counts and 22 negative controls.

A payment strand is an ordered list of steps. To determine the input needed to deliver a requested output, the release walks this list in reverse. If a step cannot provide what was requested, the release can reset the working balances and retry. It then passes the available output forward from the limiting step. The tests track the two balance views independently, including the case where only the current view resets.

| Scope | Inputs | What is compared |
|---|---:|---|
| Single strand with `NDEBUG` | 2,932 | Control decisions, requests to steps, results, working view, removal set, offer count, inactivity and final step caches |
| Single strand without `NDEBUG` | 3,148 | The same observations plus the debug forward validation pass, including early stop and thrown exceptions |
| Active strands | 4,776 | The full ordered list after each of two activations, with an optional individual requeue and a suffix |
| Quality and output limit | 2,376 | Debt direction passed between steps, missing qualities, composition, quality-dependent output, rounding and tolerance |
| Prior passes | 3,456 | Whether earlier work could have affected a removal decision |

## Single-strand results

The [C++ adapter](strand-test/strand.cpp.in) runs the unchanged [result constructors and flow body](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L49-L311), [direct XRP guard](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L699-L711) and [offer count](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L308-L320). [Strand.run](proofs/Strand.lean) received the same deterministic observations. The harness tested each endpoint combination of XRP and MPT with zero through six steps. The normal cases used `-DNDEBUG`. Separate builds kept the [validation loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L273-L292).

* The two builds exercised 21,024 reverse requests, 9,092 forward requests and 6,838 validation calls across their respective inputs at each optimization level. The reverse calls included 2,276 retries with both views reset. There were 2,056 forward calls at the input cap with only the current view reset.
* Each request records the step number, direction, amount, both view identifiers, previous cache and call number. The return comparison checks success, input, output, surviving sandbox, number of offers used and inactivity. It also checks the sorted unique removal identifiers and final cache of every step.
* Of the 6,080 single-strand cases, 3,378 succeeded and 1,085 finished with at least one inactive step. For the 523 cases where an arithmetic exception escaped, the C++ harness records the exception, inspects the step state and uses the last observed removal set. The resulting diagnostic fields are fixture observations because the release returns no value on this path. A `FlowException` is handled inside the extracted method.
* The debug loop uses fresh view identifiers, can update cached amounts and can stop early. The comparison distinguishes those updates from the endpoint amounts saved before validation and the surviving working view.

Steps are supplied as typed responders. The fixture can change a response at two specified call numbers. Examples include a partial output, zero output, a mismatched input, cache values that differ from the returned amounts, failed validation, inactivity and exceptions. View identifiers distinguish a reset from the continuation of a prior call. The responder always supplies a cache after a successful call, consistent with the precondition on the unchecked endpoint accesses. Logging and diagnostic reports are inert, including `UNREACHABLE`, so synthetic inconsistency cases exercise the fallback returns. The replay does not model a process terminating at a diagnostic.

## Selection and quality

[StrandSelect](proofs/StrandSelect.lean) matched [ActiveStrands](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L513-L619) using non-null strand identifiers. Tests included an empty list, an unfiltered singleton, unavailable bounds, equal and unequal costs, limit equality and stable ordering of ties. The first activation returned 8,304 entries in total. The second returned 3,590 after requeueing. Each candidate has one step in these tests. The quality comparisons use the [release operators](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L237-L265).

[StrandSelectFold](proofs/StrandSelectFold.lean) and [StrandSelectLimit](proofs/StrandSelectLimit.lean) matched [qualityUpperBound](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L355-L373) and [limitOut](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L386-L453). Here the fixture varies up to three steps, with separate quality observations for the issuing and redeeming directions. A bound was absent 426 times and the requested output was reduced 770 times. The arithmetic adapter uses the following assumptions.

* A quality tag composes with the next tag by multiplying the accumulated tag by 17 and adding the new one. Starting parity leaves the next tag unchanged. A combined function is constant when both arguments are constant. This makes the argument order observable without requiring production decimal composition.
* A supplied projection can be absent. Otherwise the rounded output is a case-specific integer plus the function tag modulo five and the limit modulo three. The downward observation is one unit lower if the default result is above target. The fixture supplies whether this default result still meets the average quality. The three branches cover XRP, MPT and an IOU type with observed integer values.
* The [relative distance test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/AMMHelpers.h#L152-L164) uses exact rational comparison through adapter operators. Cases include equality, values within the relative tolerance and the strict boundary at one part in a billion. This comparison does not establish the release `Number` rounding behavior.

[StrandSelectPrior](proofs/StrandSelectPrior.lean) matched [isRemovalCausedByPriorPasses](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L471-L502). The adapter supplies offer presence, expiration, owner funds in both views, and LP token authorization for each side. The method classified 311 cases as potentially affected by prior passes. This is a predicate about removal candidates. It does not establish why an offer was marked or remove it from a ledger.

## Negative controls

The runner changes one release operation per temporary build. The two debug changes run against the debug group. The remaining changes run against the non-debug inputs. Each control must reproduce its recorded discrepancy count.

| Change | Results changed |
|---|---:|
| Accept direct two-step XRP to XRP strands | 78 |
| Continue past a dry reverse step | 487 |
| Treat equality with the input cap as binding | 117 |
| Skip the balance reset for the input cap | 974 |
| Retain the all-funds view during a reverse retry | 1,094 |
| Skip equality after a reverse retry | 34 |
| Ignore a later input mismatch | 46 |
| Skip the first step after a limit | 1,245 |
| Discard inactive flags on failure | 121 |
| Continue after failed forward validation | 24 |
| Start validation from the prior all-funds view | 1,862 |
| Filter a singleton by quality | 501 |
| Reject equality at the quality limit | 1,527 |
| Reverse quality preference | 1,992 |
| Push every current strand in place of the suffix | 736 |
| Reverse the composition arguments | 4,109 |
| Replace the accumulated quality function at each step | 384 |
| Round down even when the default amount meets the target | 40 |
| Disable the relative tolerance | 118 |
| Ignore the cleanup amendment | 311 |
| Ignore expiration | 311 |
| Ignore authorization loss for TakerPays | 11 |

## Replay

Run from the package root with Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__int128`.

```sh
python3 strand-test/strand_native.py
```

The runner checks the SHA-256 digests of four files in the packaged source archive. By default it rebuilds the imported modules in a temporary directory with zero trust and warnings treated as errors. The options `--lean`, `--cxx`, `--release` and `--lean-path` select custom executables, a pinned checkout or compiled imports.

This replay gives finite evidence for the extracted control flow. It does not execute production step transfers, AMM pricing, the full multi-strand settlement loop, ledger persistence or consensus.
