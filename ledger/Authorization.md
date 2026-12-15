# Authorization and replay protection

[Authorization.lean](proofs/Authorization.lean) contains two separate models based on XRPLF/rippled 3.5.0 at [fc46e966](https://github.com/XRPLF/rippled/tree/fc46e966d221aea0b78d9d3088c5c0be4151b79f). Lean checks the properties of these definitions. The correspondence with the C++ is a manual review. Neither model establishes that every transaction follows the modeled path.

## Which multisignatures count?

[`approve32_iff`](proofs/Authorization.lean#L332) characterizes the result in both directions. Given a strictly sorted ledger signer list, the modeled primary multisignature check accepts exactly when all of the following hold.

- The transaction presents 1 to 32 signers in strictly increasing order. Every account ID is positive and differs from the initiator.
- Every signature passes the supplied verification test. Every signer appears on the list and uses an allowed key.
- The sum of the corresponding ledger weights reaches the 32-bit quorum. Even after the quorum is reached, any remaining signer must still pass the checks.

The algorithm retains a cursor in the ledger list. [`walk_iff`](proofs/Authorization.lean#L160) proves it gives the same result as independently searching the entire list for each signer. [`no_duplicate_weight`](proofs/Authorization.lean#L77) proves distinct account IDs. [`walk32_exact`](proofs/Authorization.lean#L273) proves that each left-to-right accumulator addition agrees with the mathematical sum when there is enough space. The signer cap guarantees this from zero because 32 unsigned 16-bit weights sum to at most **2,097,120**. The proofs concern distinct accounts. They do not require different accounts to be controlled by different people or keys.

[`single_iff`](proofs/Authorization.lean#L20) treats the configured regular key as the first check, then the enabled master key. In [`keyOK_iff`](proofs/Authorization.lean#L45), a multisigner using its own ID is allowed if the account has no root or its master is enabled. A different ID must match the regular key on an existing root.

The model starts with a decoded primary signature object in the ordinary transaction path, an existing initiator, and, for multisigning, a present, successfully decoded, nonempty ledger signer list. It assumes valid field selection and accurate account ordering, key IDs, verification results and ledger reads. It does not implement signature algorithms, serialization, signer-list updates, cache integrity, permission delegation, sponsorship, secondary signatures, batch rules, simulation or pseudo-account gates.

## Can the same number be consumed twice?

[`trace_no_replay`](proofs/Authorization.lean#L510) proves that all consumed numbers are distinct in every finite history represented by `Trace`. This holds even after forgetting whether each number came from a Sequence or a Ticket. [`trace_rejects_old_ids`](proofs/Authorization.lean#L523) proves that the final state rejects every previously consumed number in either form, for any subsequent ticket reservation result.

The proof needs a **single continuous account history**. Initially each live ticket must be below the next sequence number. At every step the first ticket number after consumption plus the number of tickets issued must be strictly less than 2³². This bound is an explicit hypothesis. There is no proof here that all real executions stay within it. [`advance32_eq`](proofs/Authorization.lean#L408) uses the bound to prove equality between the modular arithmetic of the ticket loop and allocation of a contiguous interval.

The model includes consuming a ticket to create more tickets. A [checked example](proofs/Authorization.lean#L552) spends numbers 10, 12, 13, 11, 14 in that order. Sequence 10 creates tickets 11 and 12. Ticket 12 creates ticket 13. Spending 13 leaves 11 available. Sequence 14 follows independently.

`Trace` records only committed effects. A count of zero covers an ordinary consumption or a committed fee-only consumption. Reservation permission is a Boolean input. The model allows any issuance count satisfying the arithmetic bound. [`ticket_count_exact`](proofs/Authorization.lean#L534) separately proves the 32-bit preclaim calculation for an old count at most 250, 1–250 additions and 0–1 removals. It does not prove the stored ticket count matches the directory. The proof excludes failed commits, account deletion and recreation, sequence wraparound, competing histories, and storage or rollback correctness. It does not rely on transaction-ID deduplication.

## Source correspondence

| Model | Release source |
| --- | --- |
| Authorization entry conditions | [Preclaim checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L166-L208) and [signature dispatch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1011-L1107) |
| Single key, multisigner cursor, account roots, weight and quorum | [Transactor.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1123-L1312) |
| Signer cap, order, verification input and initiator | [STTx.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STTx.h#L48-L49), [multiSignHelper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L485-L559) and [checkMultiSign](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L581-L600) |
| Weight type and list assumptions | [SignerEntries.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/SignerEntries.h#L31-L38), [sorting](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/account/SignerListSet.cpp#L48-L64) and [list validation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/account/SignerListSet.cpp#L240-L296) |
| Sequence and ticket decoding, admission, consumption | [STTx.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L204-L218), [checkSeqProxy](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L759-L834) and [consumption and deletion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L865-L964) |
| Application order and fee-only reset | [Transactor::apply](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L980-L1007) and [Transactor::reset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1454-L1479) |
| Ticket count and contiguous issuance | [Limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/transactors/system/TicketCreate.h#L21-L51) and [TicketCreate.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/system/TicketCreate.cpp#L32-L134) |

From the package root, run `lean -t 0 proofs/Authorization.lean` with Lean 4.19.0. The file imports only `Std` and reports the axiom dependencies of the main results.
