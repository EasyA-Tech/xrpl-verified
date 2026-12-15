# Object boundaries, field order and duplicate detection

[ObjectOrder.lean](proofs/ObjectOrder.lean) proves exact success and error conditions for a model of one [`STObject::set` invocation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L211-L279). Its input is a finite list of classified tokens. A field token holds a complete decoded [`Template.Field`](proofs/Template.lean#L19-L26). The other tokens represent an object end marker, an array end marker, or an unrecognized field ID. The model preserves the input order of accepted fields.

## When parsing succeeds

[`parse_ok_iff`](proofs/ObjectOrder.lean#L281-L298) proves that success with fields `xs` and remaining tokens `rest` is equivalent to all three conditions below.

1. **Object boundary.** At depth zero, the entire input consists of field tokens for `xs`, and `rest` is empty. At a positive depth, the input consists of those field tokens, one end-of-object marker and exactly `rest`. This excludes unknown fields and array markers from the object body. [`nested_suffix`](proofs/ObjectOrder.lean#L377-L390) proves that appending more tokens after a successful nested object only extends the unread suffix.
2. **Ordering.** If `requireCanonicalOrder` is true, every earlier code is strictly smaller than every later code. [`ordered_cons`](proofs/ObjectOrder.lean#L140-L158) lifts the executable comparison against the immediately preceding code to this all-pairs condition. The check runs before adding each ordinary field.
3. **Distinct included codes.** The [separate duplicate pass](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L269-L278) sorts included fields by code and looks for adjacent equal codes. [`adjacent_iff` and `duplicates_iff`](proofs/ObjectOrder.lean#L98-L138) prove equivalence to absence of repeated codes in the original included list. The proof uses a sorted permutation, so equal-key sort stability does not matter.

[Strict mode](proofs/ObjectOrder.lean#L346-L367) implies uniqueness of *all* scanned field codes. An equal or descending adjacent pair produces an order error, and a final duplicate error is impossible. [Relaxed mode](proofs/ObjectOrder.lean#L368-L376) permits arbitrary order and still requires distinct included codes. For an input consisting solely of binary fields this covers every code.

The [declaration](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STObject.h#L124-L126) defaults to depth zero and relaxed order. [Transaction deserialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L78-L98) and [ledger entry deserialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STLedgerEntry.cpp#L47-L71) call `set(sit)`. [Validation deserialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STValidation.cpp#L36-L43) explicitly requests strict order. This distinction concerns that one call, without any claim that later processing admits every relaxed representation.

## First error

[`parse_error_iff`](proofs/ObjectOrder.lean#L299-L345) characterizes every failing result by a prefix of ordinary fields satisfying the requested ordering and a fault at the next token or at exhaustion, or by duplicate detection after an otherwise successful scan. Thus a later scan error can precede reporting a duplicate in relaxed mode.

| Encounter at this depth | Result |
|---|---|
| Exhaustion at positive depth | `missingMarker` |
| Object end at depth zero | `topMarker` |
| Array end inside the object | `arrayMarker` |
| Unrecognized ordinary field ID | `unknown` |
| Strict mode, current code at most the preceding code | `nonCanonical` |
| Completed scan, repeated included code | `duplicate` |

A nested object ends as soon as the scanner consumes its first object end marker. Errors in the remaining tokens belong to the caller.

## Connection to registered formats

[`check`](proofs/ObjectOrder.lean#L392-L409) runs the scanner and then [`FormatCheck.check`](proofs/FormatCheck.lean#L8-L16) with the supplied transaction or ledger entry kind. [`check_iff`](proofs/ObjectOrder.lean#L470-L517) proves that success is equivalent to correct framing, requested ordering and acceptance by the selected registered template, with exactly its prescribed slot layout. The proof derives the included-code uniqueness condition from the template's per-code bounds. [The error theorems](proofs/ObjectOrder.lean#L433-L468) preserve the implementation order of the modeled stages, with scan failures first, unknown kind next, then template errors.

For binary fields, [`rebuild_strict` and `strict_recovery`](proofs/ObjectOrder.lean#L519-L587) prove two stronger results. Given successful parsing and format checking, remove absent slots, sort present fields by code and restore the appropriate marker and suffix. The result passes strict parsing and format checking with the same slots and suffix. If the original input was strict, rebuilding gives exactly the original token stream. The proof uses [field retention and permutation invariance](proofs/FormatCheck.lean#L115-L128) and uniqueness of a strictly sorted permutation. It establishes equality of decoded tokens, with no assertion of byte-level canonicalization.

## Assumptions and limits

- The caller classifies [field IDs](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L448-L469) correctly, including the special object and array markers recognized [before lookup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L224-L249). A field token stands for a registered, present field with a valid decoded payload. The model handles unknown IDs after successful ID decoding. Truncated or malformed IDs, payload decoder failures and nested template failures remain outside the model.
- [`getSortedFields`](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L923-L946) omits absent fields and uses [`WithAllFields = true`](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STObject.h#L435-L440). Under the [packed code assumptions](Template.md) and [`shouldInclude` rule](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L270-L280), this gives the low-16-bit index test `index < 256`. Abstract nonbinary fields can be supplied to the scanner for generality. The binary corollaries require the index bound explicitly.
- `nested` encodes the distinction between zero and positive depth. Each inner value is one token at the current level. [Constructor depth limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L66-L72), recursive array and object parsing, and [inner template invocation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L258-L264) require separate verification. The strict flag applies to this invocation.
- The composition assumes the supplied kind and table correspond to the caller's selection. It does not decode the type field, identify an absent or ill-typed type tag before selection, or prove that nested objects use the top-level format registry. The scan theorem is independent of the registry and also applies to other callers. The model omits exception text, mutable state and cursor position after a throw. Its correspondence to the release C++ is by source inspection.

