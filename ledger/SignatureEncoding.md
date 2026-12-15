# Signature formats and the library boundary

[Lean parser](proofs/SignatureEncoding.lean) · [Signature dispatch](proofs/SignedClose.lean) · [Implementation comparison](EncodingNative.md) · [Closing theorem](Validation.md)

[The single-signing path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L448-L474) passes the public key, signing data and signature to [verify](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L305-L329). The executable model checks the public-key format and canonical signature encoding, then calls a parameter representing the appropriate library. `SignedClose.encoding` proves that this decision agrees in both directions with the numerical and library conditions for any valid packet in the restricted grammar.

## What the encoding proofs establish

**Ed25519.** [The implementation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L154-L176) requires 64 bytes. The last 32 bytes, interpreted as a little-endian unsigned scalar, must be below 2²⁵² + 27742317777372353535851937790883648493. `order_value` evaluates the big-endian constant. `ed_iff` proves the lexicographic comparison exactly implements the numerical bound. The library receives the key with the leading ED removed, the entire signing message and the signature. The rule-dependent [key-encoding test](FlightKey.md) occurs earlier in preflight.

**secp256k1.** [The release parser](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L48-L75) reads two DER integers. [The classifier](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L113-L152) requires a 0x30 sequence, matching one-byte body length and a total of 8 to 72 bytes. Both parts have tag 2, lengths 1 through 33 and nonnegative, minimally padded, nonzero encodings. No suffix may remain. For curve order `G` the ordinary call to [verifyDigest](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PublicKey.h#L245-L249) uses the default requirement for a fully canonical encoding.

| Lean result | Meaning |
|---|---|
| `part_iff` and `parse_iff` | The parser succeeds exactly on the stated framing and components. It recovers the full bytes and, for a single component, the exact unused suffix. |
| `numeric_bounds` | Every parsed component on byte inputs is positive and fits in 264 bits. |
| `shorter` and `unique` | A shorter valid component encodes a smaller value. Equal byte lengths and values imply identical component bytes. |
| `canonical_unique` | Two parses yielding the same pair of integers have identical complete encodings. This concerns a fixed pair. It gives no uniqueness result for all signatures on a message. |
| `full_iff` and `secp_values` | The fully canonical branch requires 0 < R < G and 0 < 2S ≤ G. |
| `hash_message` | The library receives the first 32 bytes of the modeled SHA-512 on the exact signing message. |

**Source discrepancy.** The [header comment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PublicKey.h#L190-L204) describes `R < G − S`. The [implementation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L140-L151) tests `S ≤ G − S` for the fully canonical result. The parser and comparison follow the implementation. This is a discrepancy between prose and code. It provides no evidence of an invalid signature being accepted by the validator.

## What stays external

[SignedClose.result](proofs/SignedClose.lean) uses the same witness as the [validated payment proof](Validation.md). The signer-to-account function, elliptic-curve operations, point validity and libraries remain parameters. This proof establishes neither the security of an algorithm nor the correctness of a signature library. The [finite comparison](EncodingNative.md) tests 806 input rows and checks the ten-entry key table directly. The [signed examples](RootVector.md) supply additional offline interoperability evidence.
