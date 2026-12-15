# Public encoding comparison

All **806 synthetic and public-table cases** agreed across [Lean](tools/EncodingFixture.lean), two native C++ builds and a separate Python integer calculation. The [runner](tools/encoding_native.py) checks all 330 bytes of the ten-entry public table in declaration order against the first ten [transcript](evidence/encoding-cases.txt) inputs. The comparison is offline and performs no cryptographic group operations. It uses no credentials, messages, real transactions or signing software.

## Observations

| Group | Rows | Observed results |
|---|---:|---|
| K | 64 | 48 marked weak and 16 unmarked. All ten table entries, both high-bit settings for selected reduced coordinates and all 19 unreduced coordinates, plus selected lengths and prefixes. |
| E | 37 | 15 pass the Ed25519 length and scalar check. Seven lengths outside 64 and three first-half byte patterns crossed with ten second-half scalar values. |
| P | 523 | 162 accepted integer parts and 361 rejections. Every one-byte length with a fixed 35-byte payload, every first octet for a two-byte value and eleven framing cases. Accepted results must match both the extracted integer bytes and the unconsumed suffix exactly. |
| C | 182 | 133 invalid encodings, 14 canonical high-S encodings and 35 fully canonical encodings. A 13 × 13 product of integer patterns plus thirteen sequence and length cases. |

The [Lean signature model](proofs/SignatureEncoding.lean) and [weak-key model](proofs/FlightKey.lean) emit rows with a group, lowercase hex input and expected output. A dash represents zero bytes. K and E give Boolean results as 0 or 1. P gives `none` or `value/remainder`. C gives 0, 1 or 2 for invalid, canonical high-S or fully canonical respectively. No cursor position is asserted on a failed integer parse. The transcript SHA-256 is `444f4535231bed6866f887de63ed6724c8d5a2b399cc5901ef2d28d14aa0052b`.

## Release correspondence

The runner pins the entire [PublicKey.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp) and [PublicKey.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PublicKey.h) files for rippled 3.5.0, then extracts the following portions.

* [isWeakEd25519Key](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L212-L241) uses the [release table](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PublicKey.h#L288-L342) and a reduced-coordinate comparison after clearing the high bit. An unmarked result can also mean a different prefix or size. It gives no general guarantee that a public key is valid.
* [ed25519Canonical](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L154-L173) requires 64 bytes and compares the little-endian second half strictly below the subgroup order. The first half contributes only to the size in this check.
* [sigPart and sliceToHex](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L49-L98) handle the positive integer encoding. [ecdsaCanonicality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L113-L152) checks the outer framing, the two encoded integers and their upper bounds. For accepted pairs it classifies S ≤ G − S as fully canonical. The comparison follows the executable condition in the source. The [header comment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PublicKey.h#L185-L203) prints a different formula involving R.

C++23 adapters implement a byte slice with a non-owning span and use an unsigned 33-byte big-endian array in place of the Boost-specific local type alias at lines 116–121. Valid integer parts have at most 33 bytes, and the only subtraction occurs after checking S < G. The extracted decision statements remain unchanged. The Python calculation uses signed integer decoding, shortest positive signed width, little-endian decoding, integer bounds and S ≤ floor(G/2). Agreement on these inputs is finite evidence. It does not prove equivalence for all inputs, the adapter, the compiler, cryptographic verification or the server.

## Replay

From the project root, run `python3 -B tools/check.py --mode lean` and `python3 -B tools/check.py --mode native` with the project toolchain. The first run regenerates the Lean transcript for exact comparison. The native comparison also runs separately with `python3 -B tools/encoding_native.py RELEASE TMP evidence/encoding-cases.txt`, where RELEASE is the source root and TMP is a scratch directory.

The runner verifies source and transcript digests, table bytes, group sizes and distinct inputs. It sends only group and input bytes to the native builds at `-O0` and `-O2`, withholding the expected result. Both outputs must match exactly. A separate control build reduces the allowed integer width from 33 to 32 bytes. Exactly one P result and thirteen C results change. The script checks the count and SHA-256 of the changed line numbers and results.

