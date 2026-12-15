# From proposed payment sets to a chain of ledger headers

**[BookProof.result_iff](proofs/BookProof.lean) proves an exact specification for a sequence of successful closes in the direct XRP payment model.** Given a canonical starting tree, one configuration, and a list of close times and candidate packet sets, the executable model returns exactly the certified receipts, blocks, final header and final tree. A child can contain zero, one or many payments. Changing the arrival order within any of those sets leaves the whole result unchanged, including rejection.

[Proposed and committed trees](BookTx.md) · [Balances, sequences and fees](BookBalances.md) · [History and parent hashes](BookClose.md) · [One transaction with changing rules](PayProof.md) · [All 33 invariant checks](PayDispatch.md)

## What goes into one close

1. [BookOrder.prepare](proofs/BookOrder.lean) decodes the canonical Payment wires and builds a transaction-only SHAMap. The [release consensus adapter](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/consensus/RCLConsensus.cpp#L496-L527) uses the set hash as the ordering salt. The proof uses the full 256-bit digest. The [comparator](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/CanonicalTXSet.cpp#L21-L54) orders by padded, salted sender AccountID, then sequence proxy, then transaction ID. The packets use ordinary sequences. `exact_word`, `components` and `earlier` show there is no numeric truncation and preserve increasing sequences for each sender. [BookSet](proofs/BookSet.lean) establishes distinct IDs for a successful candidate tree. [BookOrdered.permutation](proofs/BookOrdered.lean) includes repeated IDs and malformed bytes in its equality of optional results.
2. [BookBuild](proofs/BookBuild.lean) checks the actual parent state commitment before the first provisional edit. It checks child height, the supply cap, the metadata index bound and the required history rows. [BookRun](proofs/BookRun.lean) applies each scheduled packet to the current provisional tree and drops. A [virtual parent](proofs/Book.lean) allows the single-payment lemmas to be reused with that tree and supply. It keeps the parent height fixed. The [posting program](proofs/BookPost.lean) writes account changes and subtracts the charge. It does not close an intermediate ledger.
3. [BookResult.at_index](proofs/BookResult.lean) relates any committed ordinal to the original submitted packet, the proposed tree, the preceding and following executions, the current accounts, signed fee, admission checks, all modeled invariant checks and the retained state edits. The measured metadata uses the actual ordinal. The generated transaction proof opens the exact packet and affected-node bytes under the child transaction root. [BookProof.signed](proofs/BookProof.lean) specializes the result to the signature-format model with external account and verification functions.
4. [BookClose](proofs/BookClose.lean) performs one history update after all the payments and constructs one child header. The [release builder](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/BuildLedger.cpp#L51-L105) also updates its skip list after applying the accumulated transactions. [BookReplay.rebuild](proofs/BookReplay.lean) reproduces that same block with the earlier [stored-receipt replayer](RootReplay.md), computing its input codes from the returned marks. `BookReplay.same` proves exact equality with the earlier [signed checker](PaySigned.md) for every singleton input on a canonical starting tree, including rejection.

## What follows across closes

[BookPath.run](proofs/BookPath.lean) threads each returned state tree, header and remaining drops into the next close. [BookPath.permutation](proofs/BookPath.lean) allows a different input permutation for each child. It keeps the order of the children and the timing inputs fixed. The proof requires no assumption that payments commute.

| Quantity | Consequence of a successful run |
|---|---|
| Transaction bytes | Re-encoding all returned packets gives a permutation of the submitted bytes. No packet or pair of source key and sequence occurs twice. |
| Replay | The stored ordinary-payment checker rejects every already processed packet in the final tree, even with another fee setting or signing policy. |
| Signed fees | Adding their sum to the final header supply gives the starting header supply. The same equation holds for the aggregate decoded account balances. Any initial discrepancy is preserved. |
| Per-account movements | [BookHistory.balance and sequence](proofs/BookHistory.lean) give the exact net change and number of consumed sender sequences, including fee-only results. |
| Ordinary success | If all decoded AccountRoots begin with positive sequence, all posted payments in the covered execution keep the transfer. |
| History | The height increase equals the number of input sets. Each parent processed within the last 256 heights, and each processed parent at a multiple of 256, has a generated retrieval proof against the final state root. |

## Rejection and limits

[BookFailure.failure](proofs/BookFailure.lean) classifies rejection of one proposed set on a canonical tree. A wire can fail the restricted decoder, two proposed IDs can coincide, a header guard or history load can fail, or admission can stop at a specific packet after an accepted prefix. Once a candidate tree exists, the committed map cannot fail from a duplicate transaction ID. This follows from equality of the proposed and committed IDs in execution order. It does not require a mathematical assumption that SHA-512Half never collides.

The [first-pass result](BookTx.md#first-pass-application-and-retained-fees) covers the pass scheduler when no candidate is already in the new ledger and every packet qualifies at its scheduled turn. A later invariant fee claim counts as applied. A rejected set here means the model cannot certify the whole set. The release can discard, defer or retry individual transactions and still close. A list of ordinary Payments in one ledger is distinct from the [Batch transaction type](BatchExecution.md).

This path uses a fixed network, rules, signing functions and inherited fee configuration. [BookPolicy](proofs/BookPolicy.lean) states conditions for reading and carrying the same schedule. The [single-payment history](PayProof.md) separately allows varying rule snapshots. A zero-transaction close still checks the parent commitment and history. It performs no fee lookup. The model assumes other mandatory maintenance is absent or has no effect, including negative UNL updates on flag ledgers. It omits optional account fields, account creation, tickets, paths, issued assets, exchange and other transaction families. It does not prove consensus on the proposed set, arbitrary signature implementations, node-store persistence, execution of the complete C++ builder or availability of the next child.

## Executed examples

[BookFixture.lean](tools/codec/BookFixture.lean) supplies two public payment wires in reverse order at height 255. It checks that forward order produces the same child header, then closes an empty child at 257 and checks the sampled hash of ledger 256. Both payments charge 12 drops each.

| Starting destination sequence | Recorded codes | Source after both | Destination after both | Header drops |
|---|---|---:|---:|---:|
| 1 | 0, 0 | 2,949,976 | 3,050,000 | 5,999,976 |
| 0 | 147, 147 | 3,999,976 | 2,000,000 | 5,999,976 |

The zero-sequence row is synthetic. Its reachability is unknown. Both cases check an early sequence, duplicate input, later replay, altered parent commitment and a mismatched signature. The Lean fixture recognizes only the two known signing tuples. The [independent Node calculation](BookTx.md#two-payments-in-one-child) checks the signatures and 19 exported buffers for the paid example, including the two distinct transaction commitments.
