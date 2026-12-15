# Two signed test payments and four stored-state replays

[Lean input definitions](proofs/RootVector.lean) · [Lean export](tools/codec/AccountFixture.lean) · [Binary evidence](evidence/account-bytes.txt) · [Decoded objects and full hashes](evidence/account-decoded.json)

Two deterministic Ed25519 test identities were derived from public text solely for local checks. **Do not use these accounts for funds.** Both payments use the same test sender and destination. The amounts are 1,000,000 and 50,000 drops. The sequence numbers are 1 and 2. Each fee is 12 drops. The starting balances are 4,000,000 and 2,000,000 drops. No transaction was submitted.

## What is proved

[RootVector.packets](proofs/RootVector.lean) and `rows` prove that both packets and starting rows meet the restricted type and range conditions. `successful_child` applies the [one-payment theorem](RootExample.md) to the first packet, the concrete AccountRoot indices and SHA-512Half. It proves equality with the executable [builder](proofs/RootBuilder.lean), the 291-byte metadata length and the exact child header expression. The statement takes three explicit digest inequalities as premises. The two account keys differ and the first transaction ID differs from each account's previous reference. Both independent comparisons below check the inequalities on the exported bytes.

The policy used in that theorem recognizes one key, signature and signing-message tuple. Key derivation and Ed25519 verification are **tested separately**. The theorem does not prove that the cryptographic library accepts the tuple. The other three cases are executable checks of effect replay after supplying receipts. A supplied charge uses 12 drops and code 147, `tecINVARIANT_FAILED`. No failure of an actual validator invariant is asserted.

## What was executed

| Supplied effects | Sender drops | Receiver drops | Child drops | Final metadata bytes |
|---|---:|---:|---:|---:|
| Payment | 2,999,988 | 3,000,000 | 5,999,988 | 291 |
| Fee only | 3,999,988 | 2,000,000 | 5,999,988 | 151 |
| Payment then payment | 2,949,976 | 3,050,000 | 5,999,976 | 286 |
| Payment then fee only | 2,999,976 | 3,000,000 | 5,999,976 | 151 |

The second successful payment has five fewer metadata bytes because the first payment already cleared the destination flag. In the last case the receiver retains the balance and previous transaction reference left by the first payment. The second sender update refers to the first transaction at the same ledger height.

All four children here use the same synthetic two-account parent at sequence 99 and an empty maintenance journal. This isolates the payment effects. The release also [updates ledger history](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/BuildLedger.cpp#L72-L83). See the [separate history model](SkipClose.md). None of these examples represents an actual validated XRP ledger.

## Independent checks

The default replay regenerates 47 byte strings with Lean. [The Python program](tools/codec/check_account.py) uses the standard library to recalculate the SHA-512Half indices, transaction IDs, framed leaf hashes, inner nodes, two roots, parent links, aggregate balances and child header hashes. It checks the primitive signing-message layout on these packets. Its tree calculation is specialized to one or two leaves with different leading nibbles.

[The Node comparison](tools/codec/account.cjs) independently derives the keys, account names and raw IDs. It signs both messages, verifies both signatures, and checks rejection after changing the message, signature or public key for each payment. It constructs and serializes the records using ripple-binary-codec 2.11.1. It builds its own trees, including key ordering, transaction and account framing, and hashes. It compares every byte of the 47 records with Lean and checks the decoded report. See [instructions for replay](Implementation.md#independent-fixture-comparison).

These checks are on concrete examples. They do not prove a signature scheme, runtime compiler, crypto library, historical database or validator implementation correct.
