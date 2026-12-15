# Public-key encoding decisions

[FlightKey.lean](proofs/FlightKey.lean) supplies `weak` for the [common preflight](CommonFlight.md) key check. It models rippled 3.5.0's [isWeakEd25519Key and publicKeyType](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L209-L257) over lists of byte values. It concerns the acceptance of an encoding. A key that passes still needs the appropriate curve and signature verification.

The executable test checks length 33 and prefix `0xED`, compares against the [ten fixed encodings](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PublicKey.h#L288-L342), reverses the remaining 32 bytes, clears the high bit of the first reversed byte and compares lexicographically with the big-endian modulus. The ten rows appear literally in release order. Matching the constants to the release header is a source-mapping step outside the Lean proof.

* `table` proves the ten rows are distinct byte strings with the expected width and prefix and with reduced y-coordinates. `listed` proves every row is rejected. This table is an independent condition even for reduced coordinates.
* `before_iff` proves that the byte comparison on equal-length bounded lists agrees with numerical comparison. `masked` proves that clearing the sign bit is reduction modulo 2²⁵⁵ for all 32-byte inputs. `prime` identifies the comparison constant as 2²⁵⁵ − 19.
* `weak_iff` combines the tests. For byte-valued keys the result is true exactly for a 33-byte `0xED` encoding that appears in the table or has y at least 2²⁵⁵ − 19. `secp` proves this filter returns false for prefixes 2 and 3. `acceptable` removes the redundant width test given the [packet shape](PaymentPacket.md).
* `payment` specializes `invoke_payment_iff` with the concrete filter. The Ed25519 check applies when fixCleanup3_5_0 is enabled. The transaction-specific result and the signature validity classification remain inputs.

The proofs do not classify all mathematical points of a given order, derive an account ID, prove curve membership or establish the correctness of any signature library.

[The native comparison](EncodingNative.md) checks the 330 table bytes against the pinned header during replay. [Signature formats](SignatureEncoding.md) covers the next encoding checks.
