# Offer admission, cancellation and deletion in the release code

The [offline comparison](offer-test/offer_native.py) matched the [Lean fixture](offer-test/OfferFixture.lean) in **19,006 synthetic cases** at both `-O0` and `-O2`. The [report](evidence/offer.log) records results at each stage, the number of attempted removals, controls and SHA-256 digests of the input and output streams. Each case belongs to exactly one group.

| Group | Inputs | Comparison |
|---|---:|---|
| OfferCreate preflight | 8,588 | Extra-feature gate, flag mask, type-specific preflight code and signed maximum XRP spend |
| OfferCreate preclaim | 6,741 | Preclaim code and a separate call to the asset acceptance method for non-native assets |
| OfferCancel | 2,000 | Type-specific preflight, preclaim, application, directory attempts, retained offer presence, sponsor and owner count change |
| Direct OfferCancel application | 26 | Application under an independently supplied account observation |
| Direct offerDelete | 1,651 | Ordered directory calls and projected results, including an absent offer |

## What the cases show

Of the 2,000 cancellation requests, 1,951 passed type-specific preflight and 1,734 passed preclaim. Application returned success in 433 cases. It removed an existing offer in 296 and found no offer in the other 137. An absent account at application accounted for thirteen failures. The other 1,288 application failures arose from directory removal. The fixture records the call that failed and all calls before it.

The creation cases exercise preflight and preclaim independently. In the first group 5,821 passed the extra-feature check and 1,812 passed type-specific preflight. These counts can overlap. Among the preclaim cases 824 returned success. These counts measure branch results on selected observations and do not estimate acceptance rates on a network.

## Source correspondence

The runner checks fifteen pinned source digests, then inserts the selected methods and constants into an isolated [C++ adapter](offer-test/offer.cpp.in).

* [OfferCancel](proofs/OfferCancel.lean) is compared with [the type-specific methods](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCancel.cpp#L16-L70). The request must specify a nonzero offer sequence, and the observed account sequence must be greater. Preclaim and application receive separate account observations. A skipped phase is marked 999.
* The [deletion helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/OfferHelpers.cpp#L17-L63) attempts the owner's directory, the primary book, then each additional book in array order. The fixture compares every attempted reference including the directory and page numbers. Its data covers ordinary offers, domain offers and hybrid offers with zero to three additional books. It supplies every Boolean list up to six elements. Missing observations fail the next removal and excess observations are ignored. The adapter checks the offer key and the page-removal mode.
* [OfferCreate](proofs/OfferCreate.lean) is compared with [the consequences, feature, flag and preflight methods](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L59-L172) and [preclaim and checkAcceptAsset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L174-L397). The runner preserves the [OfferCreate flag definitions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L95-L101) and [mask generation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L259-L277). Inputs cover all combinations of five offer flags, zero and missing fields, both cleanup settings for zero domain IDs, XRP, IOUs, MPTs, invalid issuer combinations, asset equality, nonpositive amounts and the native amount limit.
* The adapter includes [Issue equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Issue.h#L78-L82), [asset equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L229-L245), [the bad asset predicate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L277-L283), [the reserved currency](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/UintTypes.cpp#L112-L117), [signum](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L521-L527) and [isLegalNet](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L615-L619). Asset IDs and mantissas are decoded numeric observations. The maximum spend comparison reads the value supplied to the consequences constructor.
* The preclaim group covers account absence, global freeze, positive funding, MPT issuance by the creator, cancellation sequence ordering, and times before, at and after expiration. It uses [the inclusive expiration default](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/View.h#L70-L74) and [the release comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L53-L68). Additional cases exercise authorization on both sides of a trust line, deep freeze, LP authorization, retry code changes, MPT authorization and freezing, amendment-dependent domain checks and both trade results.

## Negative controls

Each temporary control replaces one operation. The runner verifies that the number of changed comparison rows matches the recorded count.

| Change | Cases changed |
|---|---:|
| Alter the cancellation sequence equality boundary | 35 |
| Set the deletion owner count decrease to zero | 544 |
| Reverse additional book order | 272 |
| Mask out hybrid offers even with the feature enabled | 4,294 |
| Exclude the exact maximum native amount | 140 |
| Use strict expiry comparison | 29 |
| Reverse the low and high authorization sides | 1,152 |
| Remove the expired domain credential exception | 4 |
| Always apply the funding test to MPT issuers | 16 |

## Replay and limits

From the package root, with Python 3.10 or later, Lean 4.19.0 and a C++23 compiler supporting `std::views::reverse`, run

~~~sh
python3 -B offer-test/offer_native.py
~~~

The default uses the packaged source archive and compiles its Lean imports in temporary storage. The options `--release`, `--lean-path`, `--lean` and `--cxx` allow a local source tree, compiled import path, Lean executable and compiler respectively. The default compiler is `clang++`.

The adapter uses numeric stand-ins for accounts, keylets and domain IDs, a parent close time of 100 and supplied observations for issuer accounts, lines, owner directory calls, global freeze, available funds, LP and MPT checks, domain membership and trade permission. Some synthetic inputs cannot arise from well-formed ledger data. The model compares retained offer presence and the requested unit change, with attempted directory removals tracked separately. It does not execute physical directory rollback, sponsor accounting or the payment engine. These finite comparisons leave wire decoding, generic admission, offer crossing, offer placement and ledger publication outside the claim.
