# Mixed payment outcomes

[Settlement.lean](proofs/Settlement.lean) has 21 named theorems about a closed ledger with direct XRP payments, ordinary source-paid fee claims and discarded attempts. **In any finite mix of those effects, the actual charges exactly match both the decline in the supply and the decline in the sum of affected account balances.** Even when a payment and a fee claim compete for the same sequence, at most one can commit.

## What runs

An attempt supplies transaction bytes and a choice of route. `settle` processes attempts in order against the latest committed state. Each successful commit emits one receipt. The table gives the effect on integer drops and account sequence numbers.

| Route | Effect when its checks pass | Receipt |
| --- | --- | --- |
| [Direct payment](proofs/Pipeline.lean) | The source pays the amount and fee, and its sequence advances once. The destination receives the full amount. | Signed packet, with its full fee |
| [Ordinary reset](FeeOnly.md) | The tentative state is ignored. The source pays the smaller of the original fee and the balance in the committed state. Its sequence advances once. | Signed packet and actual charge |
| Discard | Same state and supply | None |

A failed check on either committing route also leaves the state intact. `no_commit` proves that dropping this attempt from the front of the list preserves the entire result for the remaining attempts. A receipt records the original packet. For [balance calculations](Roster.md), `posting` represents a reset by zero transferred drops, the same source key on both sides and the actual charge. That projection is used only in arithmetic and key selection.

## What Lean proves

`mixed_trace` combines the following properties, assuming an initially canonical model tree and a fixed policy whose account encoder and decoder satisfy `Pipeline.CodecOK`.

* **Ordering and replay.** The canonical bytes of committed packets form a duplicate-free subsequence of the inputs. Each source-key and sequence pair appears at most once, even across different routes or different packet bytes. Rejected attempts can recur. Every readable key's final sequence is its initial sequence plus the number of times it paid or incurred a fee claim as source.
* **Fees and header.** Actual charges are nonnegative and bounded in total by the original fees on committed packets. Adding the actual charges back to the final header supply recovers the initial supply.
* **Balances.** For each key, add credits and subtract debits and actual fees to recover its ending balance. Account readability is unchanged, and initially nonnegative balances stay nonnegative. `affected_before` establishes readability and nonnegativity at the start for each participating key from its first relevant commit.
* **Accounting across keys.** Each affected key appears once in the aggregate. Fees cannot exceed their starting total. `conserve` extends the balance equation to any duplicate-free list covering every affected key. The initial difference between that sum and the header supply can be nonzero.

## Source correspondence and limits

The release's [direct payment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L796-L876), [ordinary fee adjustment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1392-L1481) and [closed-ledger commit and fallback](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1761-L1827) motivate these effects. The route is an external input to this theorem. Applying it to a concrete execution requires establishing which route applies and that all omitted checks and side effects agree. A caller could select a reset for a packet that would have succeeded on the payment route.

The model uses the restricted signed packet, projected accounts and tree semantics of its imports. Cryptographic predicates, key derivation, authorization data and policy inputs remain external. It excludes tickets, sponsorship, preserved side effects such as object deletions, other transaction types, open-ledger behavior and concurrency. It does not establish that every production transaction follows these paths or that all XRP is held by participating accounts.
