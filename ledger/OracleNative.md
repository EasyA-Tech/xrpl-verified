# Comparing OracleSet and OracleDelete against the release

The [offline runner](oracle-test/oracle_native.py) compared **17,054 distinct synthetic inputs** at both `-O0` and `-O2`. Each C++ build agreed byte for byte with the [Lean fixture](oracle-test/OracleFixture.lean). The [replay log](evidence/oracle.log) records the case and result digests, phase outcomes, owner changes and controls.

| Input kind | Cases | Successful applications |
|---|---:|---:|
| OracleSet with no prior row | 2,349 | 605 |
| OracleSet with a prior row | 14,441 | 7,952 |
| OracleDelete | 264 | 32 |
| Total | 17,054 | 8,589 |

Across the successful updates, **20,579 previously priced pairs** were absent from their respective input batches. Their keys remained in the output and both the old price and scale disappeared. An explicit entry lacking a price requests deletion of the key instead. The count measures occurrences across separate cases.

## What ran

The runner checks six SHA-256 digests, copies the following source sections into a temporary [C++ adapter](oracle-test/oracle.cpp.in) and compiles them unchanged for the primary comparisons.

| Pinned section | Functions or data |
|---|---|
| [OracleSet.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/oracle/OracleSet.cpp#L35-L344) | Pair extraction, preflight, preclaim, owner changes, price-data construction and doApply |
| [OracleDelete.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/oracle/OracleDelete.cpp#L21-L88) | Preflight, preclaim, deleteOracle and doApply |
| [OracleHelpers.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/OracleHelpers.h#L12-L29) | Both reserve-count overloads and the five-pair threshold |
| [Protocol.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L441-L470), [chrono.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/chrono.h#L35-L38) and [TER.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383) | Size, scale and time limits, epoch offset and signed result codes |

The [checks](proofs/OracleCheck.lean), [series operations](proofs/OracleSeries.lean) and [application model](proofs/OracleApply.lean) receive the same decoded observations. Each phase runs only if its predecessor succeeded. The comparison covers all three return codes, the owner-count adjustment requested in the reserve query, the retained change in owner count and the complete modeled row. A phase or reserve query skipped on that input has the marker `999`. The row includes the owner, optional document ID, owner directory page, update time, provider, optional URI, asset class and every ordered base, quote, optional price and optional scale. Python also checks successful series with a dictionary computation and checks that failures retain the previous row and owner count.

Cases exercise both amendments, unsorted creation data, equal bases with different quotes, repeated keys, zero and maximum 64-bit prices, invalid scales, missing removals, metadata lengths and equality, inclusive time boundaries and strict timestamp increases. They include reserve increases and decreases, exact funding, failed directory operations and missing accounts. Page zero and an absent page are distinct.

## Controls

Five temporary C++ builds changed one operation each. The runner requires these counts of differing outputs.

| Change | Disagreements |
|---|---:|
| Exclude the lower time endpoint | 8 |
| Charge two reserve units starting at five pairs | 2,942 |
| Reverse the order amendment condition on creation | 168 |
| Start an update from all old fields, including price and scale | 7,328 |
| Decrement by only one unit on every deletion | 16 |

## Replay

From the unpacked package root, run with Python 3.10 or newer, Lean 4.19.0 and a C++23 compiler with 64-bit `size_t` and standard calendar types. The default compiler is `clang++`.

~~~sh
python3 -B oracle-test/oracle_native.py
~~~

The default reads the packaged source archive and compiles the required Lean modules in temporary storage. The optional `--lean-path` argument accepts a compiled module search path. The `--release` argument accepts a local checkout of the pinned release. Use `--lean` and `--cxx` to select executables. This optional comparison runs separately from the proof checker.

## Adapter limits

The fixture starts after decoding and transaction selection. It uses ordered 64-bit currency identifiers drawn from the wider currency domain, numeric accounts, repeated-byte strings, one optional row, one optional account and stable reads. Templates are simplified. A zero scale token stands for absence because [the format declares scale as defaulted](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/InnerObjectFormats.cpp#L126-L133) and [template validation rejects an explicitly encoded default](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L165-L181). Price presence has its own flag. The adapter supplies standard calendar types in place of the date library and evaluates the original epoch assertion.

The account starts with four owner units. The synthetic reserve is 100 plus ten times the adjusted owner count. Directory operations return supplied outcomes. Owner changes use ordinary integer increments or decrements. Failed applications project the previous row and zero owner change. Some inputs, including an owner mismatch on a keyed read, need never arise on a valid ledger.

This finite comparison excludes actual field serialization, key derivation, directory storage, account reserve and sponsorship mechanics, feature admission, fees, global invariants and outer transaction publication. It does not prove equivalence between the full C++ implementation and the models.
