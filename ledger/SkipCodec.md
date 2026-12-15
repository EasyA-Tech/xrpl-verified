# Reading the ledger history entries

[SkipCodec.lean](proofs/SkipCodec.lean) reads the exact LedgerHashes profile defined by [SkipEntry](SkipEntry.md). **An absent key and an invalid payload have different results.** This distinction matters because [Ledger::updateSkipList](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L899-L969) inserts a record when its key is absent and updates an existing record otherwise.

| Executable result from `fetch t k` | Proven condition |
| --- | --- |
| `some none` | The modeled tree lookup finds no payload. |
| `some (some r)` | The payload is exactly `SkipEntry.encode r` and `r` satisfies the row bounds. |
| `none` | A payload exists but fails the profile decoder. |

## Byte-level argument

`peel_iff` matches the type 0x0068, zero flags and LastLedgerSequence header. `readLast_iff` consumes the big-endian UInt32 and preserves the remainder. After the Hashes field header, `unframe_iff` proves that the [variable-length code](proofs/Codec.lean) declares exactly the remaining byte count. `reject_suffix` proves that appending any nonempty suffix to an accepted encoding causes rejection.

The [release vector decoder](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STVector256.cpp#L18-L34) checks divisibility by 32 before loading successive digests. The profile additionally requires 1 through 256 hashes. `vector_chunks` and `chunks_vector` prove both directions of the conversion, including digest order. Every byte access used by a successful parse is within a complete 32-byte chunk. `decode_iff` combines the field inverses into a necessary and sufficient condition for parsing any input.

## Storage boundary

`fetch_iff` connects [executable tree traversal](proofs/TreeUpdate.lean) to the logical lookup. `ready` converts successful reads and distinct keys into the mutation precondition for the scheduled history edits. It does not certify that a vector contains the actual ancestors or has enough room for another sample. Those facts depend on the history invariants in [SkipEntry](SkipEntry.md).

The [ledger format](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L203-L207) permits other field combinations. The profile requires LastLedgerSequence, omits FirstLedgerSequence and all optional common fields, and accepts only zero flags. Profile rejection does not establish release rejection. The input is a complete modeled tree. Database errors, missing SHAMap nodes and wire acquisition are outside this check.
