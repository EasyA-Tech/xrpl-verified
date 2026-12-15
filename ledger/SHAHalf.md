# Executable SHA-512Half and AccountRoot keys

[SHAHalf.lean](proofs/SHAHalf.lean) supplies a concrete hash function for the SHAMap model. It computes SHA-512 on a byte string, then takes the leftmost 32 bytes. The initial words are the SHA-512 values. The separately standardized SHA-512/256 algorithm uses different initial words and is outside this implementation.

| Lean function | Result |
|---|---|
| `XRPL.SHAHalf.full m` | 64 bytes in big-endian digest order |
| `XRPL.SHAHalf.hash m` | A `SHAMap.Digest` indexed by `Fin 32`. Use `List.ofFn` to obtain its byte list. |
| `XRPL.SHAHalf.accountInput a` | Two bytes `00 61` followed by the 20-byte big-endian AccountID |
| `XRPL.SHAHalf.accountKey a` | The 32-byte state-tree key obtained by hashing that 22-byte input |

The SHA-512 domain here consists of byte strings shorter than 2¹²⁸ **bits**. Account IDs are natural numbers below 2¹⁶⁰. Callers must enforce these bounds. The executable encoder retains the low-order bytes if a number exceeds the requested width. It takes an already derived AccountID. Public-key hashing and account-address decoding are separate operations.

## What Lean checks

The algorithm follows [NIST FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf), sections 4.1.3, 4.2.3, 5.1.2, 5.2.2, 5.3.5 and 6.4.

- [Padding and block recovery](proofs/SHAHalf.lean#L29-L101) prove that padding preserves the message, appends a decodable 16-byte bit count within the domain and uses the least possible number of 128-byte blocks with space for the marker and length. A remainder of 111 bytes leaves room for both. A remainder of 112 needs another block. Equal padded messages imply equal original messages within the domain. Splitting into full blocks and flattening recovers exactly the padded bytes.
- [Word decoding and scheduling](proofs/SHAHalf.lean#L155-L248) prove big-endian parsing for each of the first 16 words. The completed schedule contains 80 words, preserves the first 16 and uses the four specified predecessor positions for each later word. [Schedule reconstruction](proofs/SHAHalf.lean#L283-L300) recovers every byte of the input block from those first 16 words. All 80 round indices fit the constants table and completed schedule.
- [Boolean operations and rotations](proofs/SHAHalf.lean#L252-L281) characterize choice and majority one bit at a time and relate the four sigma operations to 64-bit rotations and logical shifts. [Working rounds](proofs/SHAHalf.lean#L301-L336) use modular UInt64 addition. An explicit inverse undoes a working-state round at fixed inputs. Iterated working rounds are injective in the starting state for a fixed schedule. This property stops before adding back the starting state.
- [Output and key layout](proofs/SHAHalf.lean#L338-L388) prove the 64-byte output length, the exact 32-byte prefix and the single-block account key input. Distinct in-range AccountIDs have distinct **inputs** to the hash. No claim about collision resistance follows.

The Lean kernel checks properties of this implementation. Constants and algorithm structure were transcribed from the standard. Neither an independent full specification equivalence proof nor a proof of the OpenSSL implementation is included.

## Release mapping

The pinned 3.5.0 release selects the [Account namespace](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L86-L90) in [keylet::account](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L232-L238). [indexHash](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L130-L135) passes the 16-bit namespace before the account identifier. The [hasher](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/digest.h#L151-L186) requests big-endian scalar encoding. [The scalar overloads](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/beast/hash/hash_append.h#L202-L222) and [argument order](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/beast/hash/hash_append.h#L430-L438) therefore give the prefix `00 61`.

[AccountID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AccountID.h#L30-L35) uses [big-endian storage](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L67-L92). Its [hash append operation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L508-L514) contributes those 20 bytes without a length prefix. The [release digest wrapper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/digest.h#L210-L221) uses [OpenSSL SHA-512](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/digest.cpp#L35-L56) and constructs a UInt256 by [copying the first 32 bytes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L181-L184).

## Executed comparisons

Lean evaluation matched both [NIST SHA-512 examples](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA512.pdf), including all 64 bytes and the first 32 bytes of each result. Separate checks against Python's `hashlib.sha512` matched on 27 byte strings from length 0 to 4,056, including 111, 112, 127, 128, 239 and 240. Each byte at zero-based index i was (13i + 7) modulo 256. Six AccountID examples also matched, including zero and 2¹⁶⁰ − 1. These are finite tests. They do not establish equivalence for all inputs.
