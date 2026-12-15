# From a ledger tree to the first offer in a book

[BookChoice.best](proofs/BookChoice.lean) identifies the exact offer selected by a successful search of a projected ledger. Its index heads the first nonempty directory in the cursor's open interval. It is also first on the page from which it was read. The tree yields the same live offer through two queries, one by account and sequence and one by the index read from the page. The retained history explains where the offer came from.

## How the selection is derived

1. [MapOrder](proofs/MapOrder.lean) proves that the first unequal four-bit branch determines unsigned big-endian order. [MapWalk](proofs/MapWalk.lean) enumerates every leaf of a canonical tree in strictly increasing key order, with no duplicates. [MapKeys](proofs/MapKeys.lean) relates this list to generated SHA-512Half paths and proves the exact least-successor and no-successor conditions.
2. [MapSupport](proofs/MapSupport.lean) proves that every key of a constructed snapshot comes from a covered offer or an assigned directory slot. [BookSnapshot](proofs/BookSnapshot.lean) uses this one tree to supply [BookTip](BookTip.md) with its ordered keys, first page entries and offer presence. [BookRange](proofs/BookRange.lean) shows that a search succeeds exactly when a nonempty directory lies strictly inside the interval.
3. [TipAccess](proofs/TipAccess.lean) takes the owner, expiration, domain, pays and gets fields from the decoded offer and recomputes membership against a supplied credential state. With fixCleanup3_4_0 enabled, acceptance in a domain book implies the same domain as the book, a successful membership check, an unexpired order and positive funds. The [stream model](Stream.md) covers the checks in execution order.

The range theorem requires that offer keys stay out of this interval and that any assigned page key inside it names a book root. Every nonempty in-range book must be represented, with all required page slots and sufficient read budget for each represented root. These are explicit hypotheses alongside the [directory and offer replay conditions](DirectoryProof.md). The construction uses the modeled tree. It does not prove the optimized C++ successor implementation or the completeness of a tree supplied by a remote peer. Balances, freezes, pool checks and strict rounding observations enter separately.

## A credential expires before the offer

[TipExample.comparison](proofs/TipExample.lean) starts from the hybrid order for account 42, sequence 12. Its credential is valid through time 1010. The order itself expires at 1200. Both books contain exactly one order, with one million drops of available XRP in the funding observation. Each test uses an independent copy of the same snapshot and a one-step budget.

| Time | fixCleanup3_3_0 | Domain book | Open book |
|---|---|---|---|
| 1010 | Off or on | Selected | Selected |
| 1011 | Off | Skipped and listed for removal | Skipped and listed for removal |
| 1011 | On | Skipped and listed for removal | Selected |
| After explicit cancellation | Off or on | No candidate | No candidate |

[BookExpiry](proofs/BookExpiry.lean) proves the exact acceptance and domain rejection criteria for these inputs. An accepted call reports the candidate and positive funds with no removals. A rejected call records that index in the consumed and permanent lists. The result says what a stream requests on this snapshot. A prior removal in one book can affect a later search of the other book. Transaction-level persistence is a separate question. The rule sets are synthetic and differ only by the specified amendment.

[BookTrial](proofs/BookTrial.lean) derives full coverage for this history. [BookBounds](proofs/BookBounds.lean) supplies the executable separation and open-interval checks, and [BookDemo](proofs/BookDemo.lean) proves the search result for both books and both snapshots. The theorem assumes `BookBounds.checked = true`. The [export](tools/codec/BookBoundsExport.lean) returns [true](evidence/intervals.txt) outside the kernel. [The replay script](tools/check.py) also checks both intervals and the selected quality using the four [independently compared address words](DirectoryRecord.md).

[The native comparison](StreamNative.md) covers 529 cursor histories and 7,034 stream cases. It is a separate check of the extracted release functions on synthetic data.
