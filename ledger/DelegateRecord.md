# Delegate row bytes and identifiers

[DelegateArray](proofs/DelegateArray.lean) encodes each permission as an eight-byte object. The two-byte array header and one-byte terminator bring a list of *n* values to 3 + 8*n* bytes. The reader preserves order and returns the remaining bytes unchanged. The array profile includes empty lists for deletion requests.

[DelegateRecord](proofs/DelegateRecord.lean) adds a nonempty-list requirement to stored rows. It encodes the accounts, flags, previous transaction ID and ledger sequence, owner page, optional destination page and optional sponsor. The profile omits LedgerIndex. The decoder accepts exactly the bounded canonical encodings. A valid row occupies 110–214 bytes. A prefix uniquely determines both the record and its suffix.

The [ledger format](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L493-L501), [common fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/LedgerFormats.cpp#L12-L20), [field numbers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L51-L464), [inner permission template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/InnerObjectFormats.cpp#L142) and [array](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STArray.cpp#L152-L161) and [object serialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L896-L945) supply the wire layout. The [limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L480) is ten permissions.

[DelegateKey](proofs/DelegateKey.lean) uses the [namespace and hash function](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L114-L135) and [ordered pair](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L525-L528). The 42-byte input consists of 00 45, Account and Authorize. Swapping distinct parties changes this input. Its SHA-512Half calculation takes one padded block. Equal keys imply equal bounded account pairs or a hash collision. The authenticated lookup checks both account fields in the payload. Proof soundness and root binding use the stated local collision exclusions.

[DelegateEncoding](proofs/DelegateEncoding.lean) starts from the empty [DelegateBook](proofs/DelegateBook.lean). Given bounded identifiers and pages, the proof derives permission widths and array bounds from actual admission and retention across arbitrary finite event lists. Each surviving row round-trips at its own key with any fitting metadata.

[DelegateVectors](proofs/DelegateVectors.lean) includes the [grant and replacement](proofs/DelegateExample.lean), a reversed pair lacking the destination page, and a sponsored ten-permission row. The [exporter](tools/codec/DelegateExport.lean) produced [ten buffers](evidence/delegate-bytes.txt). The [Node check](tools/codec/delegate.cjs) independently uses permission names with ripple-binary-codec 2.11.1, encodes and decodes four rows and compares three preimages and their three SHA-512Half digests. All ten matched offline.

Run from the package root with compiled proofs on `LEAN_PATH` and local codec dependencies.

~~~sh
lean --trust=0 -DwarningAsError=true tools/codec/DelegateExport.lean | cmp - evidence/delegate-bytes.txt
node tools/codec/delegate.cjs evidence
~~~

The format profile checks widths and framing. Grant eligibility, duplicate checks and historical retention come from separate transaction proofs. Metadata provenance, the live ledger, hash collision resistance and executable equivalence of the full server remain outside the result.
