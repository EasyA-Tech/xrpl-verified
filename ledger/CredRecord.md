# Credential and permissioned-domain record bytes

For every completed [modeled history](proofs/CredAccess.lean) starting with both collections empty, bounded inputs and bounded record metadata suffice to encode and recover the row at **any** credential or domain slot. The statement also covers an absent row. [CredBounds.roundtrip](proofs/CredBounds.lean) connects the event model to [CredStore](proofs/CredStore.lean) without requiring an extra assumption about output row lengths.

## What is proved

| Module | Results |
|---|---|
| [CredRecord](proofs/CredRecord.lean) | Canonical credential entries are 105–465 bytes. The complete decoder accepts exactly valid records encoded in canonical form. That includes both accepted states, both directory page fields when present, optional expiration and URI, issuer, subject, type and optional sponsor. Valid records have unique encodings. |
| [CredArray](proofs/CredArray.lean) | The nested credential reader recovers every issuer and type in order and preserves the suffix. Each object occupies 28 bytes plus its type length. The complete AcceptedCredentials field takes at most 923 bytes. |
| [CredDomainRecord](proofs/CredDomainRecord.lean) | Canonical domain entries are 114–1,028 bytes, including a nonempty list, sequence, owner, page and optional sponsor. Reading one entry preserves any suffix. Encoded credential and domain records differ within the first three bytes. |
| [CredKey](proofs/CredKey.lean) | Keylet preimages of 43–106 bytes uniquely identify bounded subject, issuer and type combinations. Equal hashed keys imply equal inputs or an explicit collision. A lookup checks all three identity fields. Proof paths constructed by the model recover the same record as lookup. Path soundness and equal-root binding assume the stated local collision exclusions. |
| [CredEncoding](proofs/CredEncoding.lean) | A credential row retained by [CredCleanup](proofs/CredCleanup.lean) remains encodable at the transaction key. Successful [domain sets](proofs/CredDomain.lean) supply the array bounds and preserve the record widths. Both results start with fitting prior rows, input widths and byte values. |
| [CredBounds](proofs/CredBounds.lean) | Those bounds hold across arbitrary finite interleavings from the empty model. The theorem derives `CanWrite` from word and byte bounds on each event and supplied record metadata. A failed cleanup replay which leaves the result uncertain is outside completed histories. |

Credential framing matters. Without a sponsor the record ends immediately after Subject. The theorem `sponsor_extends` shows that appending one well-formed Sponsor field yields another valid record. This decoder uses the enclosing payload boundary. The domain reader can recover a boundary directly because a terminated array follows its optional sponsor.

## Source correspondence

* [Ledger formats](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L466-L488) supply types `0081` and `0082`. [Common fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/LedgerFormats.cpp#L12-L20) include Sponsor. Both profiles include PreviousTxnID and PreviousTxnLgrSeq and omit LedgerIndex. Credential flags are zero or the [accepted bit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L198-L199). Domain flags are a supplied 32-bit word.
* [Field numbers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L51-L463), [the inner credential format](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/InnerObjectFormats.cpp#L135-L140), [array serialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STArray.cpp#L152-L161) and [object serialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L896-L945) determine the tags, field order and terminators. The model uses the [protocol limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L271-L290) of 64 bytes for the type, 256 bytes for a present URI and ten credentials in the domain array.
* [Namespace and hashing](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L114-L135), [the credential keylet](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L599-L602) and [raw slice hashing](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/Slice.h#L192-L197) give `00 44`, subject, issuer and raw type bytes. There is no type-length marker in this hash input. [Domain keylets](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L623-L634) use an explicit ID or the hash of `00 6D`, owner and sequence proxy. [CredDomainKeys](proofs/CredDomainKeys.lean) also defines the separate duplicate-check preimage using issuer and raw type.

## Replay and limits

[CredVectors](proofs/CredVectors.lean) includes an issuance and a sponsored acceptance at expiration equality, self-issuance, a ticket-based domain creation and a sponsored domain record. The [Lean exporter](tools/codec/CredExport.lean) prints [eleven hexadecimal buffers](evidence/cred-bytes.txt). The [Node comparison](tools/codec/cred.cjs) independently encodes and decodes five rows with `ripple-binary-codec` 2.11.1, constructs three preimages and checks three SHA-512Half digests with Node crypto. All eleven matched offline.

Run from the package root with compiled modules on `LEAN_PATH` and the codec dependencies installed.

~~~sh
lean --trust=0 -DwarningAsError=true tools/codec/CredExport.lean | cmp - evidence/cred-bytes.txt
node tools/codec/cred.cjs evidence
~~~

The decoders check representation bounds and canonical re-encoding. The byte layer alone allows policy-invalid states, such as repeated domain credentials or a missing subject page on a two-party credential. Separate transaction and history results impose semantic constraints. Metadata is supplied, so these proofs do not establish its provenance. The source mapping is manual. The synthetic comparison gives finite interoperability evidence. Full C++ equivalence, transaction wire formats, cryptographic collision resistance, directory storage and ledger publication remain outside these results.
