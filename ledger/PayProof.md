# Signed XRP payments across successive ledgers

**[PayProof.run_iff](proofs/PayProof.lean)** connects an executable history to a certificate for exactly the returned children and final state. It covers any finite input list that fits the sequence limits, with **one direct XRP Payment per child ledger**. The starting tree must be canonical. The relevant history keys must differ from all account keys at each representable height. The proof does not need a separate list of accounts, supplied result codes or externally computed transaction roots.

[PayPath](proofs/PayPath.lean) carries the actual parent header, SHAMap and inherited fee schedule into each step. Each input supplies one packet, one rule snapshot and close timing. The network number, account derivation and signature primitives are fixed for the run. [PaySignedFast](proofs/PaySignedFast.lean) proves that its cached implementation produces exactly the same result as the reference executor, including on rejection.

For several payments at the same child height, [BookProof](BookProof.md) derives the proposed transaction root, canonical order and committed transaction tree for a fixed configuration.

## What a certificate says

| Question | Checked answer | Proof |
|---|---|---|
| Does every output correspond to the submitted packet? | The byte lists match in order. Each child has a valid single-signed packet, the required account derivation and the modeled Ed25519 or secp256k1 checks, conditional on the supplied functions. | [Signed admission](PaySigned.md) |
| How many ledger heights are consumed? | One per returned child. The final height is the starting height plus the input count and remains below 2³². Each nonempty step checks the parent state digest. | [Path and header](proofs/PayPath.lean) |
| Can one sender sequence or one packet be included twice? | No. For each existing account the final sequence equals the starting sequence plus the number of children that use it as sender. This counts fee claims too. Neither the sender-key and sequence pair nor the packet bytes can repeat. | [Sequence totals](proofs/PayPathSeq.lean) |
| When can the invariant retry occur? | A zero-sequence destination and enabled SingleAssetVault enforcement are both necessary and sufficient after preparation. If the initial sequence scan passes, every returned child has a paid mark with code 0. No step creates a zero sequence. | [Sequence scan](PaySequence.md) and [invariant selection](PayDispatch.md) |
| Which tree entries count toward the total? | Every key whose payload decodes as a required-field AccountRoot, each counted once. Both the set and sorted order of these keys remain unchanged. | [Enumeration](proofs/PayUniverse.lean) |
| How do fees affect balances? | The sum of those balances and the header supply each decrease by the sum of packet fees. The intervening account journals constitute an accounting trace. | [Supply proof](proofs/PaySupply.lean) |
| Does the history remain readable? | Yes, given a consistent starting history and the page-key assumptions. The rolling window and sampled pages are maintained. The final tree provides paths for covered earlier parent hashes. | [History proof](PayWindow.md) |
| What happens to a rejected list? | With a coherent initial history, the executor returns no result exactly when a reachable prefix is followed by a failed validation selection. Previously computed prefixes still have their own certificates. This list interface says nothing about which transactions a validator will reschedule. | [Stopping condition](proofs/PayStop.lean) |

## Reading the supply theorem

Write `A(t)` for the sum of all decoded required-field AccountRoot balances, `H(t)` for the header supply, and `F` for the sum of authorized packet fees over the run. [PaySupply.conserved](proofs/PaySupply.lean) proves

`A(final) + F = A(start)` and `H(final) + F = H(start)`.

The difference `H − A` is therefore constant. If the decoded balances cover the starting header exactly and the total is at most 10¹⁷ drops, `PaySupply.complete` also proves exact coverage at the end and a successful checked burn. Given the initial cap, `accumulator` covers the modeled signed 64-bit additions and subtraction, including any binary grouping of the same ordered charges.

The [scan](proofs/PayUniverse.lean) follows every branch and filters by the [required-field decoder](proofs/RootCodec.lean). It ignores optional-field accounts it cannot decode, locked XRP and other entries. The proof makes no assertion about the composition of the omitted balance. It does not establish coverage of a production state tree.

## Example and reproduction

[Three two-child executions](PaySigned.md) start at ledger 255 with 6,000,000 drops. Each submits two public signed packets and ends at ledger 257 with 5,999,976 drops. One transfers twice, one transfers and then charges a fee only, and one charges two fees without transferring value. The history update creates the sampled page for ledger 256. The [executable examples](tools/codec/PaySignedFixture.lean) also check the decoded account count, balance sum and sequence scan at all three states, the two 12-drop fees, and eight exclusions. [A separate Node comparison](Implementation.md#independent-fixture-comparison) reconstructs 69 exported buffers for these histories. The examples use a fixed allowlist of public signing tuples and synthetic ledger states.

Run `sh verify.sh --mode lean` from the extracted package with the [pinned toolchain and release sources](Implementation.md). [Statements](evidence/statements.txt) and [dependency reports](evidence/lean.json) include the certificate and its components. `PayProof.every_prefix` gives both segments of any successful run, including their intermediate state. `PayProof.duplicate` covers repeated packet bytes even without a valid initial history window.

## What is still outside this result

The theorem uses the [single-payment profile](PayDispatch.md). It omits multi-transaction ordering within a child, arbitrary admission failures, paths, issued assets, new or optional-field accounts, sponsored fees, tickets and transaction-specific changes to ledger objects outside the profile. A fixed network and per-child rule and time inputs do not establish agreement on amendments, timing or transaction sets. The proofs depend on supplied cryptographic operations and separation assumptions. They do not verify an entire validator executable, the database, validator communications, distributed safety or eventual progress.
