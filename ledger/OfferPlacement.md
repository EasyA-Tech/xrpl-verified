# Offer placement in the release code

The [offline comparison](placement-test/placement_native.py) matched the [Lean fixture](placement-test/PlacementFixture.lean) on **2,944 simulated applications** at both `-O0` and `-O2`. The pinned [results](evidence/placement.log) record 1,307 inserted offers, 264 with an additional open-book entry. All inserted offers matched on the full 256-bit offer index, book keys, page numbers, owner account, sequence, amounts, expiration, domain and passive, sell and hybrid flags.

The test checks [applyGuts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L728-L1124) and [applyHybrid](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L681-L726) against [OfferDecision.apply](proofs/OfferDecision.lean) and [OfferBuild.build](proofs/OfferBuild.lean). It records the status, selected sandbox, insertion decision, tick arithmetic branch and rounded word, and the presence and amounts of the crossing request. The source selected the main sandbox 2,454 times and the cancellation sandbox 490 times. The [caller](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L1150-L1169) applies one or the other according to this Boolean. The comparison ends at the decision and projection of inserted orders.

## Cases

| Group | Cases | Main inputs |
|---|---:|---|
| Flags | 1,024 | All five flag bits in combination, both amendment settings independently, domain present or absent, unchanged, partial and fully crossed amounts |
| Tick | 690 | Tick candidates including both sides, absent fields, minimum selection, decimal rounding boundaries, zero quality, adjustment to zero and skipped MPT sides |
| Flow | 210 | Success, four error codes, open and closed ledgers, negative or zero remainders, IOC and FOK |
| MPT fees | 624 | Six rates, integer bounds and residuals immediately around the largest representable fee-adjusted quantity |
| Directories | 108 | Owner, primary and extra page observations, including successful page zero and failures |
| Early returns | 40 | Parent close time, expiration and cancellation outcomes including failed deletion |
| Reserve | 24 | Missing creator, reserve just below, equal to or above available balance and partial crossing |
| Hybrid | 224 | XRP, ordinary issued currencies, MPTs, domain and open-book rates, flags and sequence boundary |

Of the 2,818 calls to the crossing adapter, some followed tick adjustment. The application requested 181 multiplies and 181 divides. Another 64 computed the rounded rate and left the selected MPT side unchanged. When `fixCleanup3_2_0` is off the open-book directory can use the residual quality. In 120 of the hybrid orders the two directory qualities differed. When the fix is on both use the placement quality.

The fixture also compares the result of upward MPT fee rounding directly on all 896 nonnegative MPT remainder observations, independently of whether the application reaches this check. In 240 cases the result exceeds the signed 64-bit limit. Python checks each rounded gross amount or overflow against the integer ceiling formula. These additional calls reuse the 2,944 inputs.

## What runs

The [C++ adapter](placement-test/placement.cpp.in) receives source excerpts only after the runner verifies SHA-256 digests for ten pinned files. It runs both offer methods intact. It includes the release [tick rounding body](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Quality.cpp#L170-L200), [tick bounds and denominator](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L80-L97), [parity rate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Rate2.cpp#L10-L13), [expiration default](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/View.h#L70-L74), [expiration test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L53-L68), [status constants](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383), [offer transaction flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L95-L101) and [offer ledger flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L155-L157). For [mulRatio and tryMulRatio](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/MPTAmount.h#L154-L189) it uses a compiler `__int128` scalar and replaces the final Boost `convert_to` call with a cast. [OfferFee.intermediate](proofs/OfferFee.lean) bounds products on these nonnegative inputs below `2^95`. See [the price and fee proofs](OfferRate.md).

The C++ adapter records the account and sequence passed to the offer key constructor and the two assets, domain and quality passed to each book key constructor. Python independently computes [the book preimage](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L138-L197), [offer key and quality replacement](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L312-L333) with big-endian bytes and the first half of SHA-512. The fixture compares those values with [OfferIndex](proofs/OfferIndex.lean) and [OfferBookKey](proofs/OfferBookKey.lean) through the Lean order projection. The fixture theorem `quick_eq` proves its optimized computation returns exactly the projection of `OfferBuild.build`. It evaluates each digest once per key.

## Controls and replay

The runner compiles eleven temporary variants that each change one operation. The following counts are the number of rows where that change disagrees with Lean.

| Change | Rows |
|---|---:|
| Round tick mantissas down | 366 |
| Remove the v2 zero-quality skip | 48 |
| Reject equality at the maximum MPT amount | 48 |
| Omit upward fee rounding | 272 |
| Bypass fill-or-kill | 196 |
| Bypass immediate-or-cancel | 132 |
| Reject equality at the reserve threshold | 2 |
| Use the wrong amendment to choose the open-book rate | 120 |
| Replace the primary page with the owner page | 1,299 |
| Use the passive flag in place of sell | 425 |
| Reverse the missing-creator sandbox choice | 8 |

From the package root with Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__int128`, run

```sh
python3 placement-test/placement_native.py
```

The default run reads the packaged source archive and builds the fixture's proof imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout, `--lean-path /path/to/compiled/modules` to reuse imports, or `--lean` and `--cxx` for explicit executables. The comparison checks case counts, output counts, input and result digests, and every control count.

## Limits

The adapter supplies typed outcomes for ledger reads, cancellation, crossing, transfer rate, reserve and page allocation. It supplies quality observations for `getRate` and results for `multiply` and `divide`. It records the rounded quality word before conversion to an amount. The cases deliberately include combinations that would fail transaction admission and values chosen to isolate branches. They do not establish network reachability or transaction frequencies.

The comparison does not run the actual SHA key constructors in C++, Boost arithmetic, amount canonicalization, crossing engine, directory allocator, full directory metadata writes, domain credential cleanup, outer rollback or persistence. It gives finite evidence of agreement between selected release methods and the projections under the supplied observations.
