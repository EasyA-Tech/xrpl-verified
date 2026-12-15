# Comparing BookStep decisions with the release code

The [offline runner](bookstep-test/bookstep_native.py) and [Lean fixture](bookstep-test/BookstepFixture.lean) agreed on **15,656 synthetic cases** at both `-O0` and `-O2`. The [results](evidence/bookstep.log) include hashes of the input and output streams, status counts and nineteen control comparisons.

The [C++ adapter](bookstep-test/bookstep.cpp.in) runs the release methods against a supplied stream of filtered candidates. It records each callback's arguments, including calls that throw. The callback can continue, stop or raise an overflow. This exercise covers the iteration that prepares an offer for the next step in a path. The downstream payment and settlement logic remains outside the comparison.

## What matched

| Group | Cases | Observations |
|---|---:|---|
| Asset shape | 256 | Equal assets, inconsistent currency and issuer pairs, first-step MPT issuance |
| Path checks | 1,312 | Previously seen assets, issuer presence, prior steps, NoRipple flags and trade results |
| Direct policy | 576 | Self-crossing, quality equality, AMM threshold and transfer-rate adjustments |
| Trading | 3,104 | Issuer exemptions, transfer permissions, final delivery and previous step type |
| Ranking | 1,280 | Raw versus filtered tip, permanent removals, domain presence, competing AMM offer and multiple paths |
| Progress | 1,152 | Resetting quality, retaining a previously attempted quality, moving between candidates and the step budget |
| Capacity | 1,080 | First-step MPT issuance capacity, later-step MaximumAmount and issuer exemptions |
| Fees | 1,264 | Partial funding, integer rounding, zero after clipping and overflow at the 63-bit boundary |
| Authorization | 3,076 | Active versus cancellation view, transfer permissions and both trade checks |
| Callbacks | 720 | Stopping, continuing and propagating or handling exceptions |
| Quality | 1,836 | Tip selection, debt direction, composition, overflow handling and function dispatch |

### Establishing a book step

[StepPolicyCheck.check](proofs/StepPolicyCheck.lean) matched the [constructor checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1644-L1725) in 1,568 cases. The comparison includes the result and membership of the relevant input and output assets in the seen sets after the call. It distinguishes 136 malformed paths, 448 loops, 40 missing issuers, 40 absent trust lines and 80 NoRipple rejections. Another 510 returned supplied trading errors, and 314 succeeded.

[StepPolicy](proofs/StepPolicy.lean) matched 3,680 direct comparisons of the [payment and crossing policies](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L320-L590), [transfer rates and MPT permissions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1727-L1803). These compare self-cross decisions, quality acceptance, optional AMM threshold, both adjusted rates, both issuer rates and MPT eligibility. The raw quality encoding orders lower words ahead of higher words.

### Selecting a tip and adjusting its quality

[StepPolicyTip](proofs/StepPolicyTip.lean) and [StepPolicyQuality](proofs/StepPolicyQuality.lean) matched the [tip selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1193-L1280), [debt direction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L161-L165), [quality upper bound and quality function](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L603-L682) on 1,836 additional cases. They exercise single-path and multi-path competition, a missing candidate on either side, a tie that leaves the order book ahead, the domain restriction under `fixCleanup3_3_0`, and the fee waiver for an AMM offer. The comparison includes the optional threshold passed to the liquidity generator, the selected kind and raw quality, and the returns or exception categories of both methods.

A deterministic adapter supplies a raw book tip and a possible AMM candidate. It uses integer tags for quality composition. Equal rate inputs leave the quality unchanged. Otherwise it adds three times the input rate plus the output rate. A constant fee term combined with a curve produces a curve tagged with the sum. Injected exceptions distinguish failure in fee adjustment from failure when creating or combining functions. These substitutions test dispatch and argument order without implementing the production decimal arithmetic or liquidity curve.

The release selected a book tip 1,104 times and an AMM tip 452 times. It returned 1,412 upper bounds and 348 curve functions. With `fixCleanup3_5_0` active, 36 overflows inside the adjustment produced an absent bound. Another 36 propagated without that amendment, as did all 72 injected non-overflow exceptions reaching that adjustment.

### Iterating over offers

[BookStep.run](proofs/BookStep.lean) matched [forEachOffer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L771-L1105) in 8,572 cases. Payment policy accounted for 3,112 cases and offer crossing for 5,460. The C++ side instantiated all eight combinations of XRP, IOU and MPT used by this comparison. The pair codes in the report use 0 for XRP, 1 and 2 for two issued currencies, and 3 and 4 for two MPTs.

* The method entered 9,324 callbacks across 7,403 cases. Of those calls, 400 used a keyless AMM candidate and 251 marked the input as limited. The comparison checks the candidate key, offer and step quantities, owner delivery, input and output rates and input-limited flag.
* The method made 7,932 calls to the AMM helper. Of these, 344 carried no quality limit. The helper returns the supplied candidate or no offer. The comparison checks the argument even when no offer is returned.
* In 3,399 cases the stream ended with at least one permanent removal candidate. The sets contained 3,480 entries in total. The comparison separately records 265 propagated overflows. On normal return the adapter checks that its captured set and counter equal the actual return values. When an overflow escapes, the adapter records the stream at destruction and marks the exception.
* The stream consumed a supplied count of 1,000 in 279 cases. Counts include work attributed to earlier stream filtering. The fixture uses the [release counter](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/OfferStream.h#L44-L72) and [budget](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L59-L66). A supplied count of 1,000 does not imply 1,000 separate callbacks.

## Sources and assumptions

The runner checks SHA-256 digests of twelve files in the packaged source snapshot. The adapter includes the [asset and equality operations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L229-L245), [asset consistency dispatch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L322-L328), [issue equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Issue.h#L78-L82), [issue consistency](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Issue.cpp#L65-L69), [NoRipple bits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L164-L165), [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383), [quality comparisons](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L237-L265) and [parity rate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Rate2.cpp#L10-L13).

The [book constructor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L108-L136) receives synthetic ledger observations. The fixture supplies account and asset identifiers, previous-step kind, amendment flags, holdings, authorization, trade and transfer results, MPT capacity, AMM availability, raw quality, filtered offers, removal candidates and cumulative step counts. It does not recompute the order stream or generate AMM liquidity. [The stream comparison](StreamNative.md) separately checks offer selection and filtering.

The C++ code uses the [ordinary offer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/Offer.h#L139-L151) and [AMM](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/AMMOffer.h#L124-L136) funding and rate methods. It executes the [input limit helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L693-L741). The underlying offer limit operations use proportional integer scaling with the requested rounding direction. For [MPT ratios](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/MPTAmount.h#L154-L189) it substitutes a compiler `__int128` scalar and final cast for Boost's wide integer and conversion method. The other amount types use synthetic nonnegative integer ratios with the same upper bound. This exercises branch selection and argument propagation. It does not validate general IOU decimal arithmetic or the full amount conversion library.

The fixture intentionally tests helper outcomes independently, including combinations that need not be reachable on a network. This comparison excludes production AMM pricing, reverse and forward settlement, persistence and consensus. Finite agreement supplies regression evidence. It does not prove equivalence for every input.

## Negative controls

Each variant changes one operation in a temporary build. The runner requires the recorded discrepancy count for each.

| Change | Rows changed |
|---|---:|
| Ignore the second direct-asset loop check | 64 |
| Reverse the side used for NoRipple | 80 |
| Disable the self-crossing restriction | 216 |
| Reject equality at the crossing threshold | 7,075 |
| Ignore final delivery in the MPT parity decision | 490 |
| Remove the transfer exemption after a book step | 176 |
| Always consult the cancellation view for authorization | 584 |
| Treat every zero after clipping as permanently unfunded | 76 |
| Continue after a change in offer quality | 816 |
| Ignore a stale first quality | 30 |
| Ignore the ranked quality after removals | 90 |
| Treat callback overflow as a preparation failure | 117 |
| Round MPT output charges down | 48 |
| Skip the later-step input limit | 168 |
| Let the AMM win equal quality | 224 |
| Propagate every quality-adjustment overflow | 36 |
| Ignore the domain restriction during quality estimation | 64 |
| Charge the waived AMM output rate | 132 |
| Discard the curve when composing a fee | 174 |

## Replay

From the package root, use Python 3.10+, Lean 4.19.0 and a C++23 compiler with `__int128`.

```sh
python3 bookstep-test/bookstep_native.py
```

The default run checks the packaged archive and builds the fixture's proof imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` to check a pinned checkout or `--lean-path /path/to/compiled/modules` to reuse compiled imports. The `--lean` and `--cxx` options select executables.
