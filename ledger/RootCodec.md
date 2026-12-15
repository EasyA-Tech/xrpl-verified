# Canonical AccountRoot bytes for the required fields

[RootCodec.lean](proofs/RootCodec.lean) verifies an **87-byte AccountRoot** containing only the required fields. [decode_iff](proofs/RootCodec.lean#L136) proves that for every byte list and candidate record, decoding returns that record exactly when it meets the stated bounds and encoding it reproduces the complete input.

The [common ledger template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/LedgerFormats.cpp#L11-L34) requires LedgerEntryType and Flags. The [AccountRoot template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L129-L156) adds six required fields. All optional fields are absent, and fields marked SoeDefault are omitted. The byte count excludes the ledger key, tree framing and any enclosing length prefix.

## Serialization

[release_fields](proofs/RootCodec.lean#L161) proves that the encoding expands to the ordered field IDs and values below. Offsets start at zero and refer to the first byte of the field header. Headers are hexadecimal.

| Offset | Field | Header | Value bytes |
| ---: | --- | --- | --- |
| 0 | [LedgerEntryType](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L36) | 11 | 00 61 |
| 3 | [Flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L51) | 22 | 4 |
| 8 | [Sequence](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L53) | 24 | 4 |
| 13 | [PreviousTxnLgrSeq](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L54) | 25 | 4 |
| 18 | [OwnerCount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L62) | 2D | 4 |
| 23 | [PreviousTxnID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L188) | 55 | 32 |
| 56 | [Balance](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L256) | 62 | 8, native XRP |
| 65 | [Account](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L343) | 81 | Length byte 14 in hex, then 20 |

The [top-level serializer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L118-L122) emits [fields sorted by field code](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L896-L946). The codes combine [type numbers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L46-L55) and [field ordinals](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L106-L118). This profile uses only single-byte field IDs. Integers use [big-endian order](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Serializer.h#L164-L175). [NativeWire](NativeWire.md) supplies the XRP word and account byte conventions.

## Recognition and projections

The [validity predicate](proofs/RootCodec.lean#L16-L22) permits all 32-bit values of Flags, Sequence, OwnerCount and PreviousTxnLgrSeq, all 256-bit prior transaction IDs, nonzero 160-bit account IDs, and native balances from zero through 10¹⁷ drops. This matches the modeled [XRP balance bounds](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L239-L265). The nonzero account condition is an explicit restriction of this profile.

- The [decoder](proofs/RootCodec.lean#L54-L70) reads fixed offsets, checks bounds and compares a fresh canonical serialization against the entire input. [candidate_encode](proofs/RootCodec.lean#L110) verifies every read offset. [injective](proofs/RootCodec.lean#L148) rules out collisions between valid records. [wrong_length](proofs/RootCodec.lean#L175) rejects every other size. The encoder accepts unrestricted model integers, so callers need the bounds to preserve their values.
- [project](proofs/RootCodec.lean#L24) supplies the balance, sequence and password-spent flag used by [AccountJournal](AccountJournal.md). [password_bit](proofs/RootCodec.lean#L182) proves the flag test equivalent to the [release mask 0x00010000](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L136-L139).
- [final_fields](proofs/RootCodec.lean#L190) and [values_iff](proofs/RootCodec.lean#L225) connect the five retained values to [Footprint](Footprint.md). The release selects [modified fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L199-L226) using [metadata flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L134-L147).
- The stored record always includes both threading fields. [prior_fields](proofs/RootCodec.lean#L201) describes the old pair available for metadata when a transaction newly threads the record. The release [skips an already-threaded ID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STLedgerEntry.cpp#L148-L172) and [omits a zero prior ID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L604-L635). [prior_iff](proofs/RootCodec.lean#L247) and [recover_row](proofs/RootCodec.lean#L265) identify the lost information. If the prior ID is zero, reconstructing the row from the five values and optional thread also needs the previous ledger number.

## Audit and limits

All 25 named theorems were checked with Lean 4.19.0 at trust level zero with warnings treated as errors. The dependency audit found only `propext`, `Classical.choice` and `Quot.sound`. [edge_accepted](proofs/RootCodec.lean#L280) witnesses recognition at maximum field widths and balance. This is a codec boundary example. It makes no assertion that all flag combinations, owner counts or sequence values are reachable.

The C++ correspondence is manual. The model leaves production parser behavior, optional-field variants, ledger-key derivation, account authorization, owner-directory consistency and historical provenance open. A record outside this profile can be valid in the release.
