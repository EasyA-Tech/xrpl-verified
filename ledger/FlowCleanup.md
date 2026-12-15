# Offer cleanup across strand passes

[StrandFlow.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L842-L896) at XRPLF/rippled 3.5.0 separates the offers processed in the working sandbox from those retained for removal if the payment fails. The test for prior passes uses the saved outputs **before** inserting the current fill. The sandbox seen by cleanup already includes the current successful fill.

## Which keys are retained?

[StrandSelectPrior](proofs/StrandSelectPrior.lean) models [isRemovalCausedByPriorPasses](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L457-L502). A key is withheld from a new failure-set insertion only when prior output exists, fixCleanup3_5_0 is active, a base offer is present and unexpired, and at least one of the following holds.

- The owner's observed funds for the original TakerGets differ between views.
- For TakerGets or TakerPays, an issued non-XRP asset passes the base LP-token authorization check and fails it in the current view.

The test detects a possible effect of prior passes. It does not establish why an offer was marked. [StrandSelectFunds](proofs/StrandSelectFunds.lean) uses [StreamFunds](proofs/StreamFunds.lean) to derive those observations for the original owner and asset, [OfferStream.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/OfferStream.cpp#L152-L184), including the IOU issuer case and the native balance case. The signed amounts are encoded injectively for equality. The relation to permanent unfunded classification explicitly requires matching funds observations.

## Order and provenance

[FlowCleanup](proofs/FlowCleanup.lean) sorts and deduplicates the current removals and permanent set. `trace` decomposes the removal list at any member. The callback for that member sees precisely the view after the smaller keys have been processed. `clean_mem` gives exact set membership after a pass. Once retained, a key survives subsequent deferrals. Reordering or duplicating the incoming removal observations cannot change the result. [FlowCleanupViews](proofs/FlowCleanupViews.lean) specializes the callbacks to the two funding and LP authorization views, including absent and expired base offers.

[FlowCleanupTrace](proofs/FlowCleanupTrace.lean) constructs the chronological list of states that reach cleanup in the [bounded loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L730-L900). `length` proves its relation to the pass count. A stopped pass that reached cleanup is included. A sum overflow before cleanup contributes no new removals. `origin` characterizes every final retained key by an actual marked pass, including keys retained before a timeout or other later failure. `contributor` links a mark to a visited, gated strand and its quote. `published` proves that a key appears in the caller's removal list exactly when the [modeled result fails](proofs/FlowOutcome.lean) and the key was marked on at least one of those passes. Successful publication exposes the sandbox with an empty external removal list.

The model treats sandbox identifiers, base row lookup, current LP-token checks and stateful erase effects as supplied. A supplied erase includes checking whether a row still exists. Identifier equality and order have to agree with the release's key order. The theorem establishes ordered traversal and decisions under these inputs. The larger tasks of deriving every observation from a serialized ledger and proving the full directory maintenance for every erase remain separate. See [strand selection](StrandSelect.md) and the [native replay guide](StrandNative.md).
