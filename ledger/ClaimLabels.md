# Metadata for a fee shortfall

[ClaimLabels.lean](proofs/ClaimLabels.lean) adds [tecINSUFF_FEE, code 136](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L306-L316), to the admissible result labels for ordinary, closed-view payments. It uses the same [metadata format](Metadata.md), [transaction indices](Indexed.md), [mark list](proofs/Record.lean), transaction tree and [executable builder](proofs/RootBuilder.lean). The separate predicate `ClaimLabels.Allowed` preserves the original routing model.

## Compatibility

| Receipt | Allowed result codes |
| --- | --- |
| Successful payment | 0 |
| Ordinary fee-only reset | 104, 139, 145, 147 |
| Fee-only reset with a strictly positive charge below the requested fee | All previous reset labels, plus 136 |

`compatibility` proves the original predicate equals the extended one restricted to codes other than 136. `inputs_iff` lifts that equivalence to complete lists. `distinguished` proves any label from the previous set gives a different metadata envelope from code 136 for representable indices. The [release serializer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/TxMeta.cpp#L233-L264) writes the result as a byte and the transaction index as a UInt32. The encoder and decoder are unchanged.

The relation permits a label. It does not force every capped charge to keep 136. Later invariant and size checks can change the outcome. The [common fee check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L658-L679) returns 136 for a closed view with positive spendable balance below the fee. On the same snapshot, `reason_exact` proves that a [fee-only claim](FeeOnly.md) with the packet unseen admits the new label exactly when [common preclaim](CommonClaim.md) returns 136. This uses the ordinary source as payer. A balance change between preclaim and application would require separate reasoning.

## What is committed

* `shortfall_build` starts with a valid packet, an accepted signature decision, a stored source row, an invertible projected account codec and a mirror of the parent state. It requires the sequence increment to fit, supply bounds, an ordinary same-snapshot reset and common result 136. It constructs a one-receipt builder output. The projected source balance becomes zero, the sequence advances once and header supply falls by the actual charge. The generated metadata decodes to index 0 and result 136, uses at most 151 bytes and has a verified transaction-tree path to the child header's transaction root.
* `build` accepts a mixed [settlement chain](Settlement.md) with a label function, the stated mirror and count conditions, and transaction-ID separation on the receipts. It proves that the existing builder succeeds with its SHA-512Half and account-key functions. `metadata_at`, `membership` and `shortfall_record` establish the encoded index, generated affected-node bytes, label, size and [transaction-plus-metadata opening](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L597-L613). `agreement` recovers the same ordered receipts, labels and projected final state from two such maps with equal roots, given a common starting state and policy and no relevant transaction-root hash exception.
* `sample` checks the label relation with the 12-drop packet fixture. An 11-drop charge qualifies for 136. A zero charge, a full 12-drop charge and a successful payment do not.

The builder takes committed receipts and runs without system edits. These proofs leave the existing [routing log](proofs/Record.lean), [closure theorem](proofs/RootSeal.lean) and history-maintenance paths unchanged. Applying the shortfall construction to the implementation requires the [persistent reset branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1717-L1768), [successful fee capping and sequence consumption](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1443-L1482), and no subsequent result override or exclusion. The model does not prove these conditions for arbitrary live transactions or establish compiled C++ equivalence.

