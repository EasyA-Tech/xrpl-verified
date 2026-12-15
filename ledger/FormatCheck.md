# Field rules across 118 release formats

The [release inventory](Coverage.md) has two distinct code spaces. [The generated registry](proofs/Registry.lean) retains the exact declared field order and presence styles within each transaction or ledger entry. [FormatCheck](proofs/FormatCheck.lean) selects the template by code and namespace and runs the [verified template algorithm](Template.md) on a list of decoded fields.

| Namespace | Formats | Required | Optional | Omit if default | Total slots |
|---|---:|---:|---:|---:|---:|
| Transaction | 86 | 591 | 1,482 | 1 | 2,074 |
| Ledger entry | 32 | 246 | 195 | 47 | 488 |
| Combined | 118 | 837 | 1,677 | 48 | 2,562 |

These figures count slots, so a common field is counted separately in each format. The [extractor](tools/catalog.py) expands the pinned declarations, joins each format's own fields with its common fields and emits a table sorted by format ID. The presence order inside a format follows [SOTemplate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/SOTemplate.cpp#L23-L49). The checker regenerates the Lean tables and the [catalog JSON](evidence/catalog.json) from the archived release files. The C++ preprocessing and Python extraction remain trusted.

## What holds for all decoded field lists

- `Registry.indices` and `table_keys` identify each namespace with the code lists in [Catalog](proofs/Catalog.lean). `Registry.checked` establishes distinct field codes in every template, bounded non-discardable field identifiers and a required tag slot for the appropriate namespace.
- `unknown_iff` says lookup fails exactly for an unregistered type code. `accepts_iff` identifies the exact returned slots and acceptance conditions. `failure` gives the precise error class and field code when a registered format fails. `required_once` shows a successful check has every required field exactly once, including its tag field. The **value** of that tag must be checked separately by the caller.
- `exact_rules` specializes the [presence theorem](Template.md) to every format. `permute` preserves successful output under arbitrary input permutations. `retained` preserves all binary inputs with multiplicity once absent slots are removed. Serialization still has its own canonical order.
- [Shapes.lean](proofs/Shapes.lean) connects the actual modeled bytes of the [restricted Payment](PaymentPacket.md), [required AccountRoot](RootCodec.md) and [ledger history record](SkipEntry.md) to this checker. For each, concatenating the listed field encodings gives the original encoder's bytes. The corresponding field list passes the registered presence check for any supplied default predicate and opaque value identities. These three encoders omit all fields whose presence requires a nondefault value.

A field list with an invalid amount can satisfy its template. The model takes field identity, default status, decoded values and the selected type code as inputs. [The combined local checker](Decoded.md) adds nested templates, tag validation, MPT eligibility and other restrictions. General wire decoding, type-specific defaults, amendment status, signature validity and state changes require separate proofs.

## Replaying the comparison

The default check compiles [the native harness](tools/template_native.py) and runs the [Lean generator](tools/TemplateFixture.lean). Both must produce the same [8,276-line transcript](evidence/template-cases.txt), including field order, absent slots, error kinds and error codes. The case order follows increasing transaction ID, then increasing ledger-entry ID. For each format the five baseline cases come first. They are followed by the omit, default and duplicate variations for each field in template order.

## Native template cross-check

Run `python3 -B tools/template_native.py RELEASE evidence/catalog.json SCRATCH` from the verification package. The script checks SHA-256 digests of two rippled 3.5.0 files, extracts [STObject::applyTemplate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L153-L200), [isDiscardable](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L242-L246) and [field equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L276-L280) verbatim and compiles them with `c++ -std=c++23 -O2`. It prints one line per case. Success lists payload codes in template order, with a dash for each absent field. Failure identifies the first error and field code.

All 86 transaction and 32 ledger entry templates use [format-specific fields before common fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/SOTemplate.cpp#L23-L32). Each receives five baseline rows and three variations per field. Baselines cover reversed full input, empty input, required fields alone and two reversed full rows with extra indices 256 and 257. Variations omit, explicitly default or append a duplicate of one field. The 8,276 outputs include 4,593 successes, 955 missing fields, 48 prohibited defaults and 2,680 disallowed leftovers. The LF-terminated transcript has SHA-256 `7589c4a55c62b19d8a90024bb621e2493257cd733c479f5b2c0e9b9c119b773a`.

The harness substitutes containers, field objects, default predicates, logging and error plumbing. Payload identity and the reported name both use the unsigned field code. The two boundary codes are synthetic. Duplicate and unknown fields exercise the isolated routine directly, bypassing [wire parsing and its own rejection checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L211-L279). This finite test checks template ordering and errors under those substitutions. It leaves actual type-specific defaults, full serialization, exception-state equivalence and transaction execution open.
