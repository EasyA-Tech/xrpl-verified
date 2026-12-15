# Which fields enter the signing message?

[SignedFields.lean](proofs/SignedFields.lean) proves a field selection rule for **every accepted top-level object in the 86 transaction and 32 ledger entry templates**. For the restricted [direct XRP Payment](PaymentPacket.md) it also derives the complete serialized bytes and the ordinary single-signature message.

## Selection and order

The release [selects present fields and sorts by packed field code](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L923-L946). A code combines [type and field index](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L106-L118). The [mode flag](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STObject.h#L435-L441) is true for all binary fields and false for the signing message. In either mode the [index must be below 256](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L270-L274). The [discardable predicate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L232-L246) uses a different boundary. Index 256 satisfies neither predicate.

* `checked_fields` gives a strict ascending sequence with unique codes and exactly the eligible original fields, including their opaque values and default indicators. It starts from a successful [format check](proofs/FormatCheck.lean) and also covers inputs with discarded extras.
* `checked_permutation` shows that rearranging the decoded fields leaves both the accepted [template slots](Template.md) and their selected order unchanged. The proof uses Lean's merge sort and uniqueness of the strictly sorted permutation. No claim about ordering equal keys is needed.
* `signing_projection` derives the signing sequence by filtering the full one. `signing_exact` characterizes equality of signing sequences by a permutation of eligible input fields. `ignored` covers insertion of an arbitrary list of excluded fields into the selection function. Such an insertion can still fail the separate template or transaction checks.

## Exact exclusions in rippled 3.5.0

The generated [mask](proofs/SigningMask.lean) contains the seven fields declared with `kNotSigning` among the [variable-length fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L295-L311), [objects](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L432-L433) and [arrays](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L440-L466). `mask_profile` checks their intersection with each [registered template](proofs/Registry.lean) in Lean. For a field present in full serialization, `transaction_omitted` proves the following list is exhaustive.

| Transaction format | Omitted from the top-level signing body when present | Template rule |
| --- | --- | --- |
| [All transaction formats](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/TxFormats.cpp#L13-L37) | TxnSignature, Signers, SponsorSignature | Optional |
| [PaymentChannelClaim, 15](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L199-L214) | Also Signature | Optional |
| [XChainAddClaimAttestation, 45 and XChainAddAccountCreateAttestation, 46](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L505-L541) | Also Signature | Required |
| [Batch, 71](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L874-L883) | Also BatchSigners | Optional |
| [LoanSet, 80](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L967-L980) | Also CounterpartySignature | Optional |

MasterSignature appears in the mask but in none of these top-level templates. `signing_key` proves that SigningPubKey is present in every accepted transaction's selected signing fields. Its value may be empty under a separate signing policy. `ledger_unmasked` proves the two selection modes give the same result for every accepted ledger entry. This is a comparison of the two filters only.

## Payment bytes and proof boundary

`payment_agreement` starts with the eight pieces of [Shapes.payment](proofs/Shapes.lean). It derives format acceptance for arbitrary default predicates and opaque value identifiers, recovers each payload by its unique code in the same packet, and proves the full encoding equals `PaymentPacket.encode`. The signing sequence contains all seven other fields after removing TxnSignature. Adding the [ordinary transaction prefix](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Sign.cpp#L53-L98) yields `PaymentPacket.signingBytes` and agrees with [Signing.message](proofs/Signing.lean) under either amendment setting. `payment_binding` proves equality of these messages for valid packets exactly when their records agree after clearing the signature.

General selection operates on already decoded fields. The release-specific mask, registry extraction and the interpretation of absent slots are part of the source correspondence. General field payload serialization, nested object or array handling, default-value computation, wire parsing rules outside the restricted packet, authorization and cryptographic verification remain separate obligations. Excluded signature fields can still require independent validation.
