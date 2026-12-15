# What survives when an order is killed

During [application](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L754-L772), an explicit replacement removes the old order in the primary sandbox. The cancellation sandbox starts from the original view. Both receive the [stale-offer cleanup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L581-L588) after an engine reply.

[CrossingSelect.restored](proofs/CrossingSelect.lean) proves that if the decision kills the new offer and the old key is outside the cleanup list, the old order is unchanged in the selected sandbox. The same key is absent just after explicit replacement in the primary sandbox. If cleanup independently includes it, both sides clear the key. The distinction matters because the release [applies the chosen sandbox](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/OfferCreate.cpp#L1151-L1169) before outer transaction processing decides what persists.

| Stage | Checked result |
|---|---|
| [Lookup and deletion](proofs/CrossingErase.lean) | Each candidate is looked up again. A missing order produces no deletion. Each present scoped order in a sound view has the required directory references and its modeled deletion succeeds. Even a list with duplicate candidates produces at most one successful removal of each index on each side. |
| [Two directory tables](proofs/CrossingFrame.lean) | On each side the remaining pages agree with the remaining orders. For every scoped key and page, membership after cleanup equals prior membership and exclusion from the candidate list. Failed planning and missing replies make no cleanup calls. |
| [Application](proofs/CrossingReplay.lean) | The primary side runs replacement, supplied path edits, then cleanup. The cancellation side runs cleanup only. The success lists from [crossing](Crossing.md) agree with the live targets on the corresponding side. A retained placement uses the primary result, and requires a payment request permitting partial payment in the original domain. |
| [Selection](proofs/CrossingSelect.lean) | If a called payment fails with positive tick-adjusted amounts and either fill-or-kill or immediate-or-cancel is set, the decision selects the cancellation view. Each scoped page reference survives there exactly when it was originally present and its key was outside cleanup. |

## Scope

The composition assumes sound initial orders and matching directory tables, scoped keys with distinct indexes, valid path edits and a reply whose removal observations are exactly those computed from these two views. It models ordinary lookups and successful helper returns. [CrossingCleanup](proofs/CrossingCleanup.lean) treats exceptions and nonzero deletion codes separately. [The native comparison](CrossingNative.md) checks the crossing method with observations supplied.

The tables in the selection result describe the state before adding any new offer. A kill adds none. The separate placement theorem handles insertion in the retained-success model. The payment engine's choice of removals, its matched amounts and balance transfers, and any later fee-only retry remain open.
