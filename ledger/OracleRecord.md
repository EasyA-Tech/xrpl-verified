# Oracle records, transaction bytes and document keys

The five modules below prove properties of canonical byte encodings for a defined subset of OracleSet, OracleDelete and Oracle records. They use the same [transaction and row types](proofs/OracleCheck.lean) as the oracle checks. The formal claims concern Lean functions. The correspondence to release fields is manual, with a separate comparison against a JavaScript codec.

## What is proved

| Module | Main results |
|---|---|
| [OracleWire](proofs/OracleWire.lean) | An encoded PriceData object takes 47 to 60 bytes. The complete PriceDataSeries field takes at most 603 bytes for up to ten entries. Its reader recovers every entry in order and leaves any suffix untouched. Two valid encodings sharing that prefix must agree on the list and suffix. |
| [OracleRecord](proofs/OracleRecord.lean) | The unsponsored row encoder combines the modeled row with flags, previous ledger index and previous transaction ID. The reader recovers every field and preserves any suffix. The complete decoder accepts precisely valid rows in their canonical form. It rejects extra bytes. |
| [OraclePacket](proofs/OraclePacket.lean) | For each transaction subset, accepted buffers are exactly canonical encodings of valid inputs. The encodings are injective and the transaction types are disjoint. Two signing inputs for the same type are equal exactly when the decoded inputs agree after clearing TxnSignature. |
| [OracleKey](proofs/OracleKey.lean) | The preimage for the document key has exactly 26 bytes and uniquely determines the 160-bit owner and 32-bit document ID. Equal hashed keys for different bounded inputs imply an explicit hash collision. The strict reader checks the stored owner and permits either an omitted document ID or the selected one. A retained row from a coherent prior state passes that reader when its representation bounds hold. |
| [OracleVectors](proofs/OracleVectors.lean) | A concrete update passes the modeled checks. It removes one pair, adds a zero price, sets another price to the 64-bit maximum with scale 20 and clears the price of the unmentioned pair. The resulting series order, document ID, URI and owner adjustment are checked. Both rows and both transactions round-trip. |

The key reader operates on [SHAMap](proofs/SHAMap.lean) payloads. The generated membership proof for a selected key gives the same decoded result as a direct lookup. A successful supplied proof binds to the stored row under the existing no-collision assumption on the two compared walks. The same local assumption yields agreement of reads under equal roots. Failure of the reader may mean either absence or a rejected row. A row without a document field cannot establish its own document number independently of the key used to select it.

## Source correspondence

* The [ledger schema](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L450-L461), [common ledger fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/LedgerFormats.cpp#L12-L20) and [transaction schemas](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L590-L609) determine the selected fields. [Serialized types](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L43-L78) and [field numbers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L22-L459) determine headers through [Codec.field](proofs/Codec.lean). The proofs reuse the [big-endian, account and native fee codecs](proofs/NativeWire.lean) and [variable-length fields](proofs/PaymentPacket.lean).
* The [nested PriceData template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/InnerObjectFormats.cpp#L126-L133) makes price optional and scale defaulted. An explicit scale of zero is excluded. A present zero price remains distinct from an absent price. [Currency serialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STCurrency.cpp#L50-L54) writes twenty bytes. [STArray](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STArray.cpp#L152-L161) adds each object header and terminator, and [STObject](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L896-L945) orders the fields and adds the array terminator.
* [The namespace and hash input](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L112-L135) and [keylet::oracle](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L574-L578) supply `00 52`, the account and document number. [Signing data](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L175-L187) uses the [TxSign prefix](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/HashPrefix.h#L61-L65) with the signing fields. The single-sign model omits TxnSignature from that preimage.

## Replay

The [Lean exporter](tools/codec/OracleExport.lean) prints [ten hexadecimal buffers](evidence/oracle-bytes.txt). The [Node comparison](tools/codec/oracle.cjs) reconstructs the fields separately, compares encoded bytes and decoded objects using `ripple-binary-codec` 2.11.1, uses `encodeForSigning` for both signing inputs, builds the key preimage explicitly and compares three SHA-512Half digests using Node crypto. In the offline run all ten matched.

From the package root, with the compiled modules on `LEAN_PATH` and the package's codec dependencies installed, run

~~~sh
lean --trust=0 -DwarningAsError=true tools/codec/OracleExport.lean | cmp - evidence/oracle-bytes.txt
node tools/codec/oracle.cjs evidence
~~~

## Boundaries

The complete decoders parse, check representation bounds and compare against a re-encoding. The representation predicates bound integer widths and byte fields, require a nonzero scale when present, and cap the series at ten. They allow cases rejected by transaction policy, including empty series, duplicate keys and scales over 20. Field lengths in this layer use the variable-length codec limit. The separate checks impose the smaller oracle policy limits.

Rows exclude Sponsor and LedgerIndex. Previous transaction data and flags are supplied explicitly. Transactions use sequence, fee, account, one 33-byte key with a modeled prefix and one nonempty signature. Other optional common fields, tickets, multisigning and additional signing roles are outside this subset. The synthetic signature and key bytes exercise encoding only. The proofs do not establish signature validity, implementation equivalence, collision resistance, or successful publication to the ledger.
