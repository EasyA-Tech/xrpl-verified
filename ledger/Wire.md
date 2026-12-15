# Field headers across the release schemas

[Wire.lean](proofs/Wire.lean) connects the release lists in [Catalog.lean](proofs/Catalog.lean) to the header parser and encoder in [Codec.lean](proofs/Codec.lean). Its 14 theorems cover the field identifiers in all 86 extracted transaction formats and 32 extracted ledger-entry formats, including their common fields.

**A header identifies one field code and determines exactly where its payload starts.** Two fields from any pair of formats can share a header only if they have the same code. Shared fields are expected. A header alone cannot identify which format contains the field.

## Individual fields

The [field code](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L106-L118) packs a type and an index. The proof recovers them by division and remainder modulo 65,536, then calls the modeled [header writer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L106-L143) and [header reader](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L447-L469).

* `schema_field` proves that each header is one to three bytes long and decodes back to the original code, leaving **any suffix** untouched. The suffix may start with the actual payload.
* `header_iff` proves the converse for the modeled reader. Every successful parse yields an encodable code and exactly the canonical encoding followed by the reported suffix. Syntax alone does not establish membership in an allowed format.
* `cross_schema_prefix` proves that equality of two header-plus-suffix streams forces equality of both the field codes and the suffixes. Distinct headers cannot be prefixes of one another.
* `schema_distinct` and `selected_distinct` prove there are no repeated header byte strings within a format or any order-preserving selection of its fields. `registry_distinct` separately proves all 364 encodable registry headers are distinct. The other four [high-level types](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L77-L82) represent transactions, ledger entries, validations and metadata.

## Sequences and limits

`selected_roundtrip` and `selected_prefix` concern a projection formed by concatenating headers with the payloads removed. Given the number of projected headers, decoding recovers the entire selected list and any following suffix. `selected_injective` proves that two complete projections with equal bytes have equal field-code lists, even without a supplied count. The selections may come from different formats.

The actual [object writer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L896-L945) filters and sorts fields, writes each payload after its header and adds terminators where required. The sequence proof assumes the header projection has already been isolated. It does not show how to skip values, validate nested structures, select signing fields, enforce required fields, or parse a complete transaction. The source-to-list extraction in [catalog.py](tools/catalog.py) and the match between C++ and the Lean codec remain outside the kernel proof.
