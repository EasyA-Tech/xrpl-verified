# Why a direct XRP payment fits the metadata limits

[Measurement](proofs/PayMetadata.lean) · [Ordering](proofs/PayOrdering.lean) · [State-table proof](proofs/PayFootprint.lean) · [Journal checks](PayJournal.md)

**The modeled direct payment produces at most 291 metadata bytes. The ordinary fee claim produces at most 151.** Both limits include the metadata envelope. `PayFootprint.linked` ties the initial count and both byte tests in [the dispatch request](proofs/PayDispatch.lean) to the table and serialized records, then proves all three are within capacity.

## Two separate decisions in the release

1. Before the first invariant pass, [Transactor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1728-L1750) compares the table size with [5,200](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L53-L56). [ApplyStateTable::size](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L64-L80) counts erase, insert and modify actions. A cache-only entry contributes zero. For the direct transfer the count is exactly two.
2. For a closed ledger or a dry run, [ApplyStateTable](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L122-L159) builds metadata. The [serialized length comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L261-L273) is strictly greater than [918,744](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Serializer.h#L108-L122) bytes. This limit applies to the metadata itself. On overflow, [Transactor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1799-L1826) tries a plain `tecOVERSIZE` fee claim and discards that claim too if it cannot fit. An open ledger outside a dry run skips this serialization path.

`PayMetadata.measure` calculates the byte flags from the first candidate returned by invariant handling and the hypothetical reset with result 145. `candidate_same` proves that replacing the flags cannot alter the candidate or the reset used to calculate them. `measured` reduces both flags to false. `no_retry` shows that this byte check never reaches the metadata reset and cannot select its stage. A separate [invariant failure](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1779) can still lead to the sender-only result 147 before the first metadata measurement.

## From callbacks to bytes

[`PayInput.Ready`](proofs/PayInput.lean) supplies two distinct existing accounts, valid source and destination records, sequence and height bounds, positive amount, nonnegative fee, adequate source funds and the combined native balance bound. [PayStage](proofs/PayStage.lean) constructs the two-key original journal and sender-only reset journals. In [PayFootprint](proofs/PayFootprint.lean) the following properties hold for all three stages.

- `changed` proves that every visited key differs before threading. The sender sequence advances even with a zero fee. The destination receives a positive amount. The no-op test compares full encoded rows in this profile.
- `PayOrdering.ordering` identifies numerical key order with lexicographic order on the 32-byte digests. `exact_entries` proves that mapping the filtered table events through [the modified-node projection](proofs/RootEffects.lean) yields exactly the ordered payment or reset changes. This is the order used by [TxMeta::addRaw](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/TxMeta.cpp#L251-L264).
- `compatible` accounts for [threading](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L606-L636) each modified entry. When an old transaction ID already equals the incoming ID, [the release asserts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STLedgerEntry.cpp#L149-L172) that the ledger sequence matches. The theorem assumes this implication on the two input rows. The byte bounds themselves are independent of that assumption.
- `first_bytes` and `second_bytes` show that the two measured serializations equal the serializations obtained from the keyed events for the selected stage and the hypothetical fee reset. `stored` gives the actual length and decodes the outer index, result and node bytes for an index below 2³². It permits only result 0 or the applicable fee-claim range. [Dispatch](proofs/PayDispatch.lean) specializes the retained result to 0 or 147.

## Exact lengths

Let `L(r)` be 38 if row `r` has a nonzero previous transaction ID different from this transaction’s ID, and zero otherwise. `PayFootprint.exact_length` proves the following lengths in bytes, using [the field sizes](proofs/Footprint.lean) for [modified nodes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L192-L227).

| Stage | Entries | Bytes | Upper bound |
|---|---:|---|---:|
| Original transfer | 2 | 210 + L(sender) + L(destination) + 5 if the old destination password-spent flag was set | 291 |
| Either fee claim | 1 | 104 + L(sender) + 9 if the charged fee is nonzero | 151 |

The conditional addition in each row affects only the last term. The 11-byte envelope leaves at most 280 or 140 bytes for the node bodies. `PayMetadata.table` separately bounds any selection of at most two required-field AccountRoot modifications by 355 bytes, even if every projected field differs. `PayMetadata.flags` needs no validity premise to bound the fixed-width encodings themselves.

## Boundary

The profile models existing [required-field accounts](RootCodec.md), a normal sequence, a direct native transfer and an ordinary fee reset. It omits optional fields, Tickets, proposals, sponsored fees, batch identifiers and a separate DeliveredAmount field. Each of these can affect actual metadata. An arbitrary packet or out-of-range index in the unconditional size lemma has no implied validity. The proofs rely on the [metadata projection](Metadata.md) and [field encoding](Footprint.md), with normal helper returns and faithful observations. They establish the tests on those bytes without proving all release serialization code equivalent to Lean or every possible transaction below either cap.

## Applying the receipt to stored bytes

[PayEffects](proofs/PayEffects.lean) connects [the stored payment gate](proofs/StoredPayment.lean) to [the account tree update](proofs/RootMachine.lean). Given a canonical tree and an accepted packet, `total` constructs a successful update for either possible receipt. `characterized` gives both directions between an execution returning a particular tree and list of changes and the corresponding `Result`.

Both paths use the packet’s transaction ID. The paid path updates both accounts. The fee claim charges the full packet fee and advances only the sender sequence. `kept` shows that the original destination bytes survive that claim unchanged. Each result contains exact post-state reads, the ordered metadata changes, raw lookup equality off the written keys, and inverse updates that restore the original tree. `stored_drops` proves that the two decoded balances after the update plus the fee equal the two initial balances. `proofs` checks both account paths generated from the new root.

This lemma takes the charge decision as a parameter. [Dispatch](proofs/PayDispatch.lean) selects the retained branch. The lemma neither decides admission itself nor generalizes the full-fee claim to partial charges or sponsored payments.
