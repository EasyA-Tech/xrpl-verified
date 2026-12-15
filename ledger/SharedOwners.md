# Owner counts across checks and escrows

[SharedOwners.lean](proofs/SharedOwners.lean) proves owner-count safety for arbitrary finite interleavings of the six native actions in [SharedLedger](SharedLedger.md). The result tracks both object families together, including self-escrows and intervening failed operations.

## Shared invariant

A roster supplies duplicate-free watched keys. Each occupied key contributes one unit to its creator. A second directory link for the destination adds no owner unit. `tracked` sums those units by address. `other` is the stored owner count minus the tracked units. Other objects, including checks or escrows outside the roster, may account for a positive remainder.

The initial assumptions are `exclusive`, meaning each key contains at most one object across the two tables, and `counted`, meaning every remainder is nonnegative. `covered` requires each successful operation to name a watched key and each successful creation to start with both slots empty. This condition makes no assumption about the result code of any particular operation. The theorem uses only the roster’s keys. Account bounds hold for all addresses.

| Theorem | Guarantee |
| --- | --- |
| `success` | Each successful edit changes one slot and adjusts only its creator’s owner count. Other slots and their directory locators are unchanged. |
| `trace` | Every covered list preserves slot exclusivity and the exact nonnegative remainder at every address. |
| `underflow_free` | Every successful release has an existing creator with a positive count. Its decrement is exact. Creation increments by exactly one. |
| `combined` | With `room`, the preceding results hold and each account’s owner count stays below 2³² at every intermediate state, including the starting and final states. |
| `directory_frame` | Objects and page locators for every unwatched key stay unchanged throughout the projected execution. |

`room` is a conservative sufficient bound. For every address, the initial remainder plus the total number of watched keys must fit the 32-bit field. The proof allows all slots to be owned by the same account simultaneously. Without this extra bound, nonnegative remainders and freedom from underflow still hold for the natural-number model.

## Release mapping

The source adds an owner unit for [CheckCreate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCreate.cpp#L240-L257) and [EscrowCreate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCreate.cpp#L419-L441) with [one unit for an escrow without bytecode](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/EscrowHelpers.h#L587-L601). The terminal operations remove that unit in [CheckCash](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCash.cpp#L620-L640), [CheckCancel](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCancel.cpp#L81-L105), [EscrowFinish](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L415-L433) or its [late decrement](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L475-L485), and [EscrowCancel](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L110-L128) or its [late decrement](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L167-L175). The interpretation uses the [ordinary owner-count domain](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/AccountRootHelpers.cpp#L55-L92).

## Mixed example

A synthetic creator has 200 drops, a base reserve of 100 and an increment of 20. `reserve_interaction` proves that an 80-drop escrow succeeds before creating the check and fails with 129 afterwards. An escrow for 60 then succeeds with both objects present. A cash for 20 and a finish for 60 release both units. `both_closed` and `demo_safe` verify the count sequence 0, 1, 2, 1, 0 and the trace safety conditions. The fixture index function distinguishes the two namespaces without performing cryptography.

These are projected transaction effects. The proofs assume faithful directory locators and creation outcomes, exclude sponsorship and bytecode, and omit fee or sequence effects, physical directory allocation, additional transaction families and C++ implementation equivalence.
