# Memo validation on decoded transactions

[Memo.lean](proofs/Memo.lean) models the Boolean result of [isMemoOkay](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L689-L777) in rippled 3.5.0. The input is a list of top-level [decoded nodes](proofs/Nested.lean) and a function returning the optional bytes decoded from each memo field's text. **A single Memo containing only MemoData fits exactly when its payload is at most 1,019 bytes.** The limit checked in the source is 1,024 bytes of serialized array contents.

## What the validator checks

`check_iff` characterizes success by the following conditions on each top-level Memos field. `absent` proves that a transaction without Memos passes this check.

1. The field is an array. Each element is a Memo object. Its fields must be scalar MemoType, MemoData or MemoFormat values.
2. Each value successfully decodes to octets. MemoData accepts arbitrary octets. Every byte of MemoType and MemoFormat must belong to the allowed set.
3. The array contents serialize to at most 1,024 bytes.

`alphabet`, `alphabet_size` and `allowed_iff` prove the release string contains exactly 85 distinct ASCII characters. These are digits, uppercase and lowercase English letters and the 23 punctuation characters below.

~~~text
-._~:/?#[]@!$&'()*+,;=%
~~~

The test is byte membership. It accepts a literal percent sign without checking for a following escape sequence. Spaces, backslashes and non-ASCII bytes fail the text-field test. No UTF-8 or URL parser is assumed.

## Why the limit is 1,019 bytes

[STArray::add](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STArray.cpp#L152-L161) emits one Memo header, the sorted body and one object terminator per entry. The [enclosing object serializer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L895-L945) adds the Memos header and array terminator separately. The helper calls the array serializer directly. Its 2,048-byte allocation hint is independent of the [1,024-byte comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L695-L707).

| Component | Encoded size |
|---|---:|
| Memo header EA and object terminator E1 | 2 bytes per object |
| MemoType 7C, MemoData 7D or MemoFormat 7E | 1 byte per field |
| Variable length prefix for a payload of 0–192 bytes | 1 byte |
| Variable length prefix for a payload of 193–1,019 bytes | 2 bytes |
| Memos header F9 and array terminator F1 | 2 bytes outside the check |

`serialized_size` proves that summing the costs without sorting gives the length of the sorted encoding on structurally valid elements. It uses [Wire.header](proofs/Wire.lean), [Codec.vl](proofs/Codec.lean) and the release declarations for [the three blob fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L304-L306), [Memo](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L407) and [Memos](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L446).

`object_count` bounds the number of objects by 512, allowing empty objects. `payload_size` bounds each individual value by 1,019 bytes. `single_data` proves that the five bytes of overhead at that boundary are sufficient and necessary for the single-data case. `wrapped` bounds the complete field including outer markers by 1,026 bytes. `field_roundtrip` proves that reading a valid field's identifier and length recovers its payload and leaves an arbitrary suffix untouched.

## Integration and limits

- `optional_memos` proves every registered transaction template contains optional Memos. `one_array` and `check_single` prove that after successful `Nested.check` there is at most one such field, and the local result for a present array depends only on that array. Duplicate-code rejection is a separate structural check. A top-level MemoData field with no enclosing Memos is outside this helper.
- [STBlob](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STBlob.cpp#L37-L51) renders text through [strHex](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/strHex.h#L11-L30) and serializes the raw bytes as a variable-length field. `hex_roundtrip` and `check_blobs` prove the modeled [strUnHex](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/StringUtilities.h#L44-L103) recovers all byte strings emitted by the modeled uppercase hexadecimal renderer. The payload function must accurately represent the field value. No separate length oracle is required.
- The model assumes typed, decoded objects with ordinary binary fields, no hidden or omitted slots, and successful serialization. It returns a Boolean and does not reproduce diagnostics, exception behavior or resource limits. The C++ implementation serializes before inspecting the contents. On malformed input the model's cost calculation serves only the Boolean check. The proof does not establish C++ equivalence, Boost implementation correctness, or acceptance by the [other local and transaction-specific checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L898-L931).
