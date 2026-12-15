# Sequence numbers across one stored payment

[Step proofs](proofs/PaySequence.lean) · [Executable scan](proofs/PositiveScan.lean) · [Payment builder](PayLedger.md) · [Stored evidence](proofs/PayEvidence.lean)

**Every successful build from a positive starting tree retains the transfer with result 0 and leaves a positive child tree**, within the single-payment model and the tree and key assumptions below. A positive tree means that every key whose payload decodes as an ordinary [required-field AccountRoot](RootCodec.md) has a nonzero sequence. The property ranges over all keys, including keys outside the two transaction participants.

## How to establish the starting property

`PositiveScan.check` visits the finite SHAMap, traverses each inner node’s sixteen branches and checks the sequence of each leaf that decodes. It returns true precisely when the list of matching zero-sequence keys is empty. `check_iff` proves equivalence with `PaySequence.Positive` for a canonical tree. The layout requirement ensures that every inspected leaf can be retrieved at its recorded key. A failed scan has a witness with the exact leaf bytes, decoded row and a generated path that verifies against the state root.

`PaySequence.pair` proves positivity for any two distinct keys storing valid positive rows. `example_pair` instantiates this construction with the synthetic sequence numbers 1 and 3 from [RootExample](RootExample.md). A run of the scan accepted that pair and rejected all three ways to set at least one sequence to zero. This gives a concrete tree-level example. It makes no claim of reachability from genesis.

The scan ignores unsupported or malformed payloads. This includes accounts with optional fields outside the decoder. Canonical SHAMap structure alone gives no guarantee of complete object decoding. Interpreting the scan as covering every ordinary account in a production snapshot would require an additional coverage proof.

## The step law and its assumptions

`PaySequence.sequence` takes a [PayBlock.Result](proofs/PayBlock.lean) with the planned history edits and a [HistoryPayment.Loaded](proofs/HistoryPayment.lean) witness for those rows. It makes the following predictions for any queried key. `seq` returns an optional natural number, keeping an absent account separate from a present account with sequence zero.

| Key | Before | After |
|---|---|---|
| Sender | Packet sequence | Packet sequence plus one |
| Destination | Its stored sequence | The same sequence, even if its balance or flags changed |
| Recent or due historical LedgerHashes page | No decoded account | No decoded account |
| Every other key | Its optional sequence | The same optional sequence |

The [preclaim check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L772-L795) compares the ordinary sequence to the account’s sequence. The [normal write](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L865-L879) and the [fee reset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1458-L1482) both consume it. `source`, `destination` and `word` use the admitted packet, the final decoded rows and the explicit premise that the next sequence is less than 2³². They show that adding one to the unsigned 32-bit word agrees exactly with natural-number addition. This does not establish safety at the excluded wrap boundary.

[Ledger-history maintenance](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L899-L969) can change raw bytes at keys other than the sender and receiver. `skip` uses [PayMaintenance](proofs/PayMaintenance.lean), the loaded pre-state, and a verified post-state insertion or replacement. At these keys the old value is absent or encodes a [LedgerHashes row](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L203-L209). The new value encodes LedgerHashes. Type 104 differs from [AccountRoot type 97](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L129-L135), so neither side decodes as an account. For keys outside the participants and the maintenance list, the raw lookup is unchanged. `every` also applies to any maintenance list with this decoded equality at edited keys. `plain` handles an empty list.

## Consequences

- `posted` gives the increment and its upper bound at every previously present account. `absent` proves exact preservation of absence. `counter` translates the law to the [numeric counter](proofs/RootTotals.lean) that assigns zero to a missing account. `high` puts every consumed packet below the sender’s new counter. `no_replay` shows the same packet bytes cannot pass the restricted admission check against the immediate child with the same account indexing and cryptographic interface.
- `preserve_iff` characterizes positivity of the child by positivity at every old key except the sender. The sender advances even on a fee claim. `PositiveScan.remaining` gives the precise change in membership of the zero-sequence list.
- In this profile, the only fee-only branch follows a zero-sequence destination with the [pseudo-account check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1127-L1163) [enforced](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1187-L1213). `unblocked`, `paid` and `mark` eliminate that branch when the parent is positive. They recover the original full check, the paid receipt and result 0 in the decoded metadata.
- `PositiveScan.reduced` proves equality of the restricted builder and the earlier success-only builder, including rejection. `preserved` carries the executable check through any returned block. These program-level statements assume a canonical input tree and separation of relevant history keys from account keys, as in [PayLedger](PayLedger.md).

The results concern a direct payment with existing accounts, an ordinary sequence, a sender-funded fee and the stated history updates. Ticket consumption, account creation or deletion, arbitrary maintenance and other transaction families can follow different sequence rules. The proofs neither require every valid XRPL account to have a positive sequence nor eliminate the release’s other fee-claim paths.
