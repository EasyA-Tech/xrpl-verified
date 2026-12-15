# One direct payment through ledger construction

[RootExample.lean](proofs/RootExample.lean) proves that the [required-field ledger model](proofs/RootSeal.lean) can close a block containing one successful direct XRP payment. The theorem `success` covers a family of signed-packet byte strings and starting records. `nonvacuous` instantiates every premise with explicit synthetic data.

**A transfer of 1,000,000 drops with a 12-drop fee reduces the modeled supply from 6,000,000 to 5,999,988 drops.** The sender and receiver are distinct existing keys. The state tree starts with precisely two [required-field AccountRoot rows](RootCodec.md).

| Account | Before | After | Sequence | Password-spent flag |
| --- | ---: | ---: | --- | --- |
| Sender | 4,000,000 | 2,999,988 | 1 → 2 | Clear throughout |
| Receiver | 2,000,000 | 3,000,000 | 3 → 3 | Set → clear |

## Inputs and results

The input `Profile` requires a [valid restricted packet](PaymentPacket.md) with the stated amount and fee, sequence 1, and two valid rows with matching addresses and starting projections. The key function must distinguish the two addresses. If a row already references this transaction ID, its previous ledger number must be 100. The hash function is a parameter. A single inserted transaction requires no assumption about collisions between different transaction IDs.

The modeled policy uses a 1,000,000-drop reserve and a permitted destination. It identifies the selected key as the source signer and accepts exactly that key, signature and signing preimage as a tuple. `matching_tuple` states this explicitly. This verifier makes no cryptographic claim. Actual key derivation, signature checking and linkage of protocol policy to the input records require separate evidence.

`application` and `scheduled` establish the successful route from the encoded packet with passing external observations. The [direct payment arithmetic](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L796-L876), [sender fee](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L983-L1008) and [closed-ledger burn](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1786-L1801) motivate these effects. The model has no extra maintenance edits. The abstract account projection used for admission has a separate encoding. The child state root uses the [two stored rows](TreeUpdate.md).

`exact_execution` fixes the one metadata record to a paid receipt, result code 0 and the [generated affected nodes](RootEffects.md). The transaction index is 0. The envelope is 215 bytes plus 38 bytes for each previous reference emitted. `exact_tree` identifies the entire resulting tree with the two updated records. The transaction tree is the singleton containing the original signed packet and indexed metadata.

`child_exact` identifies every field of the resulting header. The synthetic parent is ledger 99 with prior time 990, close time 1000, zero parent and transaction hashes, the starting account root, resolution 10 and flags 0. Ledger 100 has the computed parent hash, both computed roots, prior time 1000, close time 1010, resolution 10 and flags 0. The times and agreement flag are fixed test inputs.

## Explicit witness

`nonvacuous` uses the artificial packet from [PaymentPacket.lean](proofs/PaymentPacket.lean), small synthetic keys and a constant hash returning 32 bytes of value 1. Each row has previous ledger 99 and a previous ID comprising 32 bytes of value 2. Both references are emitted, so the example attains 291 bytes of metadata. A constant hash deliberately provides no security. This witness establishes mathematical existence only. It is separate from any external signed vector and makes no claim about network acceptance, validation, a public ledger or implementation equivalence.
