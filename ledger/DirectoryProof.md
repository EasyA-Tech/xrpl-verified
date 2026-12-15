# Reading the offer and its directories from one root

[DirectoryCycle.cycle](proofs/DirectoryCycle.lean) checks two snapshots from [the hybrid example](OfferProof.md). One contains a member's order for one USD against a million drops. The other follows withdrawal of that order. In each column, all four lookups use paths generated from the same canonical SHA-512Half tree.

| Query | After entry | After cancellation |
|---|---|---|
| Offer for account 42, sequence 12 | The placed order | Absent |
| Owner directory | Exactly the offer index | Empty |
| Domain book | Exactly the offer index | Empty |
| Open book | Exactly the offer index | Empty |

An empty scan can describe either an absent directory or a retained empty root. [DirectoryExample](proofs/DirectoryExample.lean) proves no nonroot pages are needed and that the descriptor for each book generates its address. The cycle also checks the book invariant for each of the three modeled root insertions.

The premise of the cycle is the distinctness bit for four address words. [DirectoryMember](proofs/DirectoryMember.lean) derives address separation from this one premise. [The fixture comparison](DirectoryRecord.md) computes that bit and checks the underlying bytes independently. This concrete computation runs outside the kernel. The cycle theorem is conditional on its result.

## What generalizes

* [DirectoryRange](proofs/DirectoryRange.lean) starts from an empty offer projection. After a completed replay every stored index points to an in-scope live offer whose row contains that page reference. Links fit into 64 bits and every index vector fits the [typed encoding](DirectoryRecord.md).
* [DirectoryOverlay](proofs/DirectoryOverlay.lean) assigns page bytes over a canonical tree. Missing pages erase their keys. Reads at assigned keys recover the page and unrelated lookups are unchanged, given address separation. Each proof path is checked against the new root.
* [DirectoryScan](proofs/DirectoryScan.lean) follows next links, checks the predecessor at each step and verifies the root's last-page pointer. On a valid chain with agreeing reads it returns every index in order exactly when the budget covers the nonroot pages. With less budget it returns no result.
* [DirectoryProof.combined](proofs/DirectoryProof.lean) composes these statements with [offer recovery](proofs/OfferStore.lean). Given coverage of one directory, the scanned list contains a covered offer key exactly when the same tree returns an order referencing that directory. A recovered order also has an explanation in the retained event history. The separate `metadata` theorem recovers the normalized page metadata.

The general construction requires in-scope keys, representable fields, distinct addresses, coverage of all required positions and the conditions of [directory replay](DirectoryChain.md). The input supplies flags, metadata and descriptors. Only the concrete example here ties both book descriptors back to the order. Trees encode a projection of the modeled rows, excluding balances, unrelated owners and the rest of the ledger. The reader checks generated paths. Arbitrary external paths, full ledger roots and collision resistance require separate arguments.
