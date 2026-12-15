# What the transaction root says about payment order

For the supported payment model, **the same parent state and transaction root determine the ordered receipts, actual charges and post-payment state** under the stated assumptions. This result uses indexed metadata whose success markers agree with the committed branches. The candidate lists can differ, including the attempts that were excluded.

[Source proof](proofs/Ordered.lean) · [Measured execution](proofs/Record.lean) · [Worked example](proofs/Measured.lean) · [Size bounds](Footprint.md)

## Why the index matters

The [transaction SHAMap](TxMap.md) is keyed by transaction ID. Insertion order alone leaves the same root when the set of keys and payloads stays fixed. Each closed-ledger payload contains the original signed transaction and metadata. For the [ordinary metadata layout](Metadata.md) with no parent batch or delivered amount override, the 32-bit index records the number of preceding committed transactions. The proof starts from zero and assumes no inner batch transactions. Original signatures remain part of the committed bytes.

[Ordered.Faithful](proofs/Ordered.lean) requires a valid envelope at each position, the actual zero-based index there and a one-byte code equal to zero precisely for a paid transfer. The condition itself does not determine which nonzero error occurred. The [construction](Indexed.md) uses 104 and 139 for persistent claims and 145 and 147 for replacements.

1. Equal roots of two canonical transaction trees give equal trees unless a compared pair of node inputs exhibits a hash exception. The proof treats a nonempty hash of zero as an exception in addition to a collision of different inputs.
2. A payload match yields the same signed packet and identical metadata bytes. Envelope injectivity fixes the index and result code. Looking up each position on both sides, including the ends of the lists, gives equality in order and equality of transfer versus charge-only branches.
3. At a common state, a transfer of a fixed packet has a unique result. A charge-only claim replays from that original state with a uniquely capped fee. [same_chain](proofs/Ordered.lean) applies this argument successively. The code and index never have to encode the actual fee separately.
4. [observed](proofs/Ordered.lean) uses [conditional cross-height agreement](Ancestry.md) for a parent and child already in two qualifying histories. Subject to the hash assumptions for the two account trees and transaction tree, the ordered receipts, actual fees, metadata, post-payment states, child states after maintenance and headers agree.

This compares two supported histories. It does not recover transactions from a hash, deduce the order of excluded attempts, establish the availability of records or prove that a network will agree on a ledger.

## Deriving the metadata from a run

[Record.seal_output](proofs/Record.lean) strengthens [the basic header construction](Pipeline.md). The caller supplies two candidate affected-node byte strings per payment and external observations for invariant checks, resets and persistent changes. The model measures the candidates to derive the two size flags, sets metadata presence for this closed-ledger profile and routes the packet against the state at its turn. A large first body selects the retry body if a retry commits. Rejection contributes no record.

For any supported run with at most 2³² commits, the proof constructs a log in execution order. Its result code comes from the actual modeled decision for that attempt. The chosen body fits the byte limit. Distinct committed packet bytes allow each marked result to be found uniquely. The proof then constructs the envelope, verifies its exact index, result and selected body, inserts the paired packet and metadata into the transaction tree and checks inclusion against the child header. It assumes the same codec, parent representation, sequence bound, transaction ID binding and disjoint maintenance conditions as [Seal](proofs/Seal.lean).

The caller is still responsible for the candidate body content, sorting by ledger index, threading and complete account fields. The code does not derive all of those bytes from the server's journal. The base [three-branch examples](SealWitness.md) supply size outcomes directly and use one-byte tags. They illustrate the general caller contract and do not satisfy this stronger envelope requirement.

## Concrete check with two modified accounts

[Measured.example_block](proofs/Measured.lean) uses the original synthetic packet and constructs metadata for the two modified accounts. Their addresses are 1 and 2, the account keys are synthetic big-endian indexes and the previous transaction references are test data. The model supplies the [password-spent flag](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L138) on the receiver before the payment. It serializes both account changes in key order. The source sequence and balance change, as do the receiver flag and balance. The receipt has result 0 at index 0. The metadata is **291 bytes**. The proof checks decoding and transaction inclusion against the child header with a remaining supply of 5,999,988 drops.

The [size proof](Footprint.md) bounds the modeled ordinary two-row payment at 291 bytes and its one-row reset at 151 bytes. Even the more permissive field-change bounds of 355 and 183 bytes stay far below 918,744. Under these assumptions neither the first nor the second metadata-size failure can occur. The limit on the number of affected entries is independently satisfied. The argument requires AccountRoots containing only the specified required fields, with no extra writes. It does not cover optional stored fields or every payment. The fixture's signature predicate and account representation remain synthetic.

The [stored account extension](RootReplay.md) derives the affected-node bytes for each included record from successive AccountRoot updates. [Signed examples](RootVector.md) exercise both single and repeated writes.

The [independent codec comparison](Implementation.md#independent-fixture-comparison) replays the example against another XRP serialization implementation. Its [decoded records](evidence/fixture-decoded.json) show the sender, receiver, prior values and final values used in the test.
