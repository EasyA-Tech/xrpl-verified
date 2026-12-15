# Exact restoration of account bytes

[RootUndo.lean](proofs/RootUndo.lean) proves a mathematical inverse for [required-field replay](proofs/RootReplay.lean). **If the original payloads are saved before each write, restoring them in reverse order recovers the original canonical tree exactly.** Every lookup and the state root are therefore restored for any hash function. This argument requires no assumption about hash collisions.

## Saved data and guarantees

* `one` proves that any successful `applyOne` on a canonical tree admits a restoring journal. `admitted_one` applies it to a modeled commitment and the relation between the account projection and stored bytes. A transfer saves two payloads. A plain fee claim saves just the payer's payload. The old bytes include the previous transaction ID and ledger number.
* `backup` reads each old payload at the corresponding receipt boundary and pushes a block of updates in reverse write order. Repeated writes to the same key save its successive intermediate values. `capture` proves that a successful replay always produces a stack, and `unwind` proves the exact keys, lengths and inverse effect. The updates use the ordinary [SHAMap mutation model](Mutation.md).
* `admitted_trace` combines this result with a chain of modeled commits. It requires a consistent account codec, a ledger height that fits in 32 bits and a [mirror](proofs/RootView.lean) of the watched addresses covering the receipts. `cut` proves that undoing any suffix first recovers the intermediate tree at that boundary. The remaining updates recover the starting tree.
* `byte_count` counts the saved payloads only. Each required-field account occupies 87 bytes, so a payment adds 174 bytes and a plain claim adds 87. Keys, journal records, tree nodes and storage overhead are excluded.

## Limits

The inverse is a construction for this proof. [Ledger::rawReplace](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L585-L595) serializes an existing record and delegates the replacement to [SHAMap::updateGiveItem](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L824-L866). [ApplyContext::discard](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/ApplyContext.cpp#L45-L55) rebuilds a tentative view. No claim is made that the release maintains this inverse stack or permits reversing a validated transaction.

The saved payloads and final tree must belong to the same successful replay. The proof does not recover old bytes from public metadata alone, authenticate the stack, restore a ledger header or transaction map, or model database durability, crashes, concurrent writes and physical rollback.
