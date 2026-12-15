# Offer placement, order and cancellation

[OfferTrace.combined](proofs/OfferTrace.lean) links the [delegated credential example](DelegateProof.md) to a hybrid offer. The member has a credential valid through close time 1010. Its order asks for one USD issued by account 84 in exchange for one million drops. The crossing observation leaves the entire amount available for placement.

| Action | Result proved in the example |
|---|---|
| Submit at 1010 | The modeled owner directory, domain book and open book each allocate page zero. All three pages contain the same offer index. |
| Read the stored offer | The proof path under the generated offer-tree root recovers the order in the [270-byte fixture](proofs/OfferVectors.lean). |
| Cancel with the next sequence | All three references disappear. The offer leaf is absent. |
| Instead submit at 1011 | The initial domain check defers expired credentials under the selected rules. Application returns code 148 and the order projection stays empty. |

[OfferDemo](proofs/OfferDemo.lean) constructs the example and checks these decisions. [OfferWitness.cycle](proofs/OfferWitness.lean) replays the allocations and removals. The example assumes three distinct delegation and credential addresses and distinct domain and open-book directories. The [delegation](tools/codec/delegate.cjs) and [order](tools/codec/offer.cjs) comparisons check those assumptions independently for these values. They do not prove general hash injectivity.

## What holds over a history

[OfferStore.combined](proofs/OfferStore.lean) applies to arbitrary finite histories in the model starting with empty order and directory projections. The history must meet the scope and input conditions, and replay must obtain exactly the directory pages used by the committed placements. For every covered offer decoded from a generated proof path, the following hold.

1. **The last placement exists.** [OfferHistory](proofs/OfferHistory.lean) identifies the retained transaction at the key and rules out later placement at that key. Surviving reductions keep the asset pair, references, flags, expiration and quality. Neither residual quantity increases under the model’s comparison in units of 10⁻⁹⁶.
2. **The placement passed the modeled checks.** [OfferCall](proofs/OfferCall.lean) combines permission, preclaim, domain review and application. Given a corresponding [joint history](proofs/DelegateJoint.lean), a delegated placement traces to a grant for value 8 at that snapshot. A domain placement has the access evidence proved for that history at the given close time. Each order event supplies its own snapshot.
3. **The references agree in both directions.** [OfferProof](proofs/OfferProof.lean) links the row to page contents and to a walk of each corresponding directory. [OfferState](proofs/OfferState.lean) and [OfferPages](proofs/OfferPages.lean) prove preservation of the index relation, uniqueness within pages, capacity and deletion. Once a cancellation commits, the row and references stay absent until another placement at the key.
4. **Book pages preserve arrival order.** [OfferFIFO](proofs/OfferFIFO.lean) proves that the live indexes are a subsequence of the arrivals on that page. With distinct arrivals, filtering to surviving keys gives the exact page. Owner indexes use sorted insertion. Price priority across a matching engine is a separate obligation.
5. **The tree stores bounded Offer records.** [OfferCodec](proofs/OfferCodec.lean) propagates the input bounds through creation and partial reduction. [OfferStore](proofs/OfferStore.lean) writes changed rows and deletes removed rows over the finite read scope. It proves canonical form and lookup agreement with the projected book. Metadata comes from the supplied event stamp. The credential tree, offer tree and directory table are distinct projections.

## Release correspondence and remaining assumptions

[Admission](OfferCreate.md) and [cancellation](OfferCancel.md) cover the typed decisions and helper calls. [Pricing](OfferRate.md) covers the tick, quality word and MPT fee bounds. [OfferDecision](proofs/OfferDecision.lean) gives an exact placement criterion for the modeled [application routine](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L729-L1124). [OfferResult](proofs/OfferResult.lean) covers residuals, immediate-or-cancel, fill-or-kill, insufficient reserve and the [sandbox choice](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L1152-L1168). [OfferBuild](proofs/OfferBuild.lean) constructs the row, including the open-book rate selected by the cleanup amendment. [Directory chains](DirectoryChain.md) connect to orders through [the allocation replay](proofs/OfferChain.lean). [Offer record encoding](OfferRecord.md) includes positive XRP, IOU and MPT amounts.

[OfferBook](proofs/OfferBook.lean) considers retained successful transactions. [OfferEdit](proofs/OfferEdit.lean) accepts a specified sequence of old-order removals and positive, nonincreasing reductions. The proof does not derive those edits from matched payments, show that an arbitrary supplied removal was justified or prove the optimal crossing price. Other assumptions include well-formed amounts, successful arithmetic observations, sequence or ticket data, pre-fee balance, account and trust-line observations, outer rollback and address separation. Directory replay excludes broken links and legacy empty nonroot tails. The projection does not reconstruct persistent fee-only cleanup, full metadata threading, balance changes, signature validity or other transaction families’ edits.

[Directory scans](DirectoryProof.md) extend this history to typed directory bytes under the same root. [Crossing and cleanup](CrossingReplay.md) derive a class of old-order removals from a payment-engine reply and two matching views.

Four finite comparisons complement these proofs. [Admission and cancellation](OfferNative.md) covered 19,006 cases. [Placement](OfferPlacement.md) covered 2,944 cases including 1,307 inserted offers. [Directory operations](DirectoryNative.md) covered 15,759 operations. [Crossing](CrossingNative.md) covered 7,091 cases. Each guide specifies the code extracted from the release and the observations supplied to the test.
