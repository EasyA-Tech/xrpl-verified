# Payment metadata and the size limit

[Metadata.lean](proofs/Metadata.lean) models the three outer fields of transaction metadata for the restricted direct XRP Payment. The caller supplies the serialized affected-node elements in ledger-index order. The model assumes DeliveredAmount and ParentBatchID are absent.

## Byte layout

The following table gives the exact bytes of the outer envelope. Field IDs are hexadecimal. The metadata is delimited by its enclosing transaction-map frame.

| Field | Type and ordinal | Bytes | Width |
| --- | --- | --- | ---: |
| [TransactionIndex](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L79) | UINT32, 28 | `20 1C` then the big-endian index | 6 |
| [AffectedNodes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L445) | ARRAY, 8 | `F8`, supplied element bytes, then `F1` | 2 plus element bytes |
| [TransactionResult](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L21) | UINT8, 3 | `03 10` then the result byte | 3 |

[TxMeta::addRaw](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/TxMeta.cpp#L233-L264) orders nodes by LedgerIndex and serializes the object. Although getAsObject sets TransactionResult first, [STObject::add](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L896-L946) sorts by [field code](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L106-L118). The [type numbers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L46-L65) therefore place UINT32 before ARRAY before UINT8. [STArray::add](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STArray.cpp#L152-L161) writes each element's field ID, contents and object terminator `E1`. Those bytes belong in the supplied array body. The outer encoder supplies `F8` and `F1`. It emits no top-level object terminator.

[release_fields](proofs/Metadata.lean#L60) relates the layout to the field-ID model of [Serializer::addFieldID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L107-L142). [decode_iff](proofs/Metadata.lean#L68) characterizes recognition for every complete input blob. [injective](proofs/Metadata.lean#L53) proves that equal encodings imply equal 32-bit indices, 8-bit codes and array-body bytes. The width premises matter because the low-level encoder retains the low bytes of natural-number arguments. [payload_binding](proofs/Metadata.lean#L169) extends this guarantee to equality of complete [TxMap](TxMap.md) payloads, including the transaction bytes.

## Exact size and decision

The envelope adds **11 bytes**. The [release limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Serializer.h#L112-L121) is 918,744 bytes, so **918,733 bytes** is the largest array body that fits. [boundary](proofs/Metadata.lean#L119) proves that one additional byte exceeds the limit. [ApplyStateTable](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L261-L292) supplies the current transaction count as the index and checks the serialized metadata length before insertion. The external variable-length prefix used for transaction-map storage is outside this count.

- [routed_code](proofs/Metadata.lean#L125) proves that every applied result from [Routing](Routing.md) is 0, 104, 139, 145 or 147. [supported_bounds](proofs/Metadata.lean#L104) checks the release's result conditions, including avoidance of the unset sentinel 255. The raw envelope decoder permits the whole byte domain. [envelope_iff](proofs/Metadata.lean#L140) adds the decision and size restrictions.
- [measure_exact](proofs/Metadata.lean#L190) derives the two overflow observations from the supplied first and replacement array bodies. [measured_output](proofs/Metadata.lean#L205) proves that for a 32-bit index the selected metadata fits whenever the model applies the transaction. Exclusion produces no envelope.
- [two_oversize](proofs/Metadata.lean#L217) proves that if both bodies exceed the limit **and the second attempt is reached**, the model excludes the transaction after two attempts with code −181, matching [the fallback branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1802-L1827). Earlier reset or invariant failures can prevent that second attempt.

## Scope

The decoder uses the known end of the metadata frame to read the four-byte suffix. It preserves arbitrary intervening bytes, including internal bytes equal to delimiters. Recognition establishes outer framing only. The proofs leave nested object syntax, node construction, sorting, threading, correspondence to ledger mutations and generation of the supplied candidates open. They do not prove C++ equivalence. The results about a raw envelope also do not authenticate its transaction index or result against an actual ledger.
