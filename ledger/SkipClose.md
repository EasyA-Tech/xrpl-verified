# Committing the ledger-history updates

The [release close path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/BuildLedger.cpp#L72-L83) applies transaction effects, calls `updateSkipList` and then flushes the modified trees. A model containing only payment writes omits a step that can change the state root. [SkipClose.lean](proofs/SkipClose.lean) adds the [LedgerHashes updates](SkipEntry.md) between the payment replay and the computation of the child header.

[The three boundary examples](SkipFixture.md) compare builds with and without the history edits and check the resulting header bytes independently.

## What actually gets written

Given a parent numbered P, the child is P + 1. The first row below is written only on the periodic step. The second is always written when building a child with a representable sequence number.

| Ledger row | Condition | Operation |
|---|---|---|
| Historical page | P is divisible by 256 | Append the parent hash at the key for page ⌊P / 65,536⌋. |
| Recent history | Every child | Remove the oldest hash if the input already has 256 hashes. Append the parent hash. |

Each edit sets LastLedgerSequence to P. An absent row is inserted, an existing row is replaced. The current hash goes into the corresponding row once. The entry contains no transaction metadata, so it updates the state tree independently of the transaction tree.

## The proof boundary

1. `present_iff` checks supplied old rows against the complete serialized payloads, or checks absence, using the actual state tree. When a historical page is due, the two history keys must be distinct. The test is an equality check against supplied records. It does not parse arbitrary LedgerHashes records.
2. `ready_plan` and `disjoint` establish the mutation preconditions given appropriate key separation. The generic closure theorem requires maintenance keys to be disjoint from all account indices. That is a mathematical premise on keys. The builder does not enumerate the address space.
3. `apply_eq` proves that the executable history writes agree with the mathematical mutation journal. `close` constructs a [stored closure](RootReplay.md) and proves that the executable builder reproduces it using the admitted receipts and their actual result codes. This requires the starting header relation, initialized projection, modeled schedule and index and transaction-ID conditions in the theorem.
4. `inclusion` proves lookup and proof-path verification for the resulting history bytes. `sound` adds valid row sizes, last sequence and newest parent hash under the old-size and historical page invariants. `recent_proof` connects a window that was already correct before the update to the child's state commitment. Every positive target within the preceding 256 heights has the expected hash in the committed recent record.

The [integrated payment builder](PaymentResult.md) fetches the required prior rows itself using the [LedgerHashes decoder](SkipCodec.md). Historical page capacity and the supplied prior chain matter. Matching the bytes of a row with an invalid history is insufficient to apply `sound`. The builder does not certify that the old chain is genuine. These proofs cover the specified history writes. They leave other system transactions, amendment processing, flag-ledger voting, persistence and crash recovery open.
