# Oracle price series

[OracleSeries](proofs/OracleSeries.lean) proves that OracleSet computes the same number of currency pairs during preclaim and after updating the stored series. This holds for any stored series with distinct keys and any update that passes the pair checks. The proof covers arbitrary list lengths. The transaction checks the input size and resulting size separately.

## Which prices survive

The [update loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/oracle/OracleSet.cpp#L230-L274) builds a new ordered map containing only the old currency keys. The old price and scale do not enter this map. The following cases exhaust the possibilities for any key, by `updated`, `omitted` and `update_mem`.

| Incoming pair | Old pair | Stored result |
|---|---|---|
| Price present, including zero | Either | Exact incoming price and optional scale. An absent scale stays absent. |
| Price absent | Present | The key is removed. |
| Price absent | Absent | Preclaim reports a missing pair. |
| Pair omitted | Present | The key remains with both price and scale absent. |
| Pair omitted | Absent | No entry. |

In `example_update`, the original keys are (5,6), (1,2) and (3,4). The update removes (3,4), adds (1,3) and supplies a new price without a scale for (5,6). The proof computes the result in key order. The untouched (1,2) remains unpriced, and (5,6) loses its old scale.

## Checked correspondence

- `accepted_iff` equates the [left-to-right scan](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/oracle/OracleSet.cpp#L89-L115) with the predicate used by preclaim. Each base differs from its quote, each key occurs once across additions and deletions, the scale respects the [limit of 20](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L467-L470), and a missing price is allowed only for an existing oracle. All failures in this scan return the same malformed-transaction code.
- `collected_plan` and `observations_equal` prove that the scan and the compact model yield identical pair sets up to ordering, the same resulting count and the same missing-pair flag after the [old-row loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/oracle/OracleSet.cpp#L138-L173). These comparisons of the two preclaim models allow duplicate old keys.
- `missing_iff` and `miss_iff` give the exact missing keys under distinctness. `update_perm` proves the written key list is a permutation of the planned keys. `start_count` and `update_count` justify both inputs to the [reserve calculation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/OracleHelpers.h#L12-L29), which uses one unit through five pairs and two units above five. Distinct old keys matter because preclaim reads the old array length and application first builds a map.
- On [creation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/oracle/OracleSet.cpp#L306-L323), `create false` copies the input, and `create true` orders it. `create_plan`, `create_count`, `create_perm` and `create_read` prove agreement on count and content. Every accepted creation has prices and no deletion requests.
- `create_distinct`, `create_valid`, `update_distinct` and `update_valid` establish and preserve distinct keys, different currencies per key, bounded scales and no scale on an unpriced stored entry. `update_invariant` gives the same ordered result for arbitrary independent permutations of valid input and distinct old rows. `create_invariant` covers creation with the order fix. All updates use the ordered branch.
- Keys are [base then quote](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/oracle/OracleSet.cpp#L35-L41). Each [currency](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/UintTypes.h#L39-L42) uses [big-endian byte comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L590-L615). `currency_bound`, `bytes_equal` and `currency_order` justify comparing two 20-byte values by their projected natural numbers. `sort_order` proves strict lexicographic order for distinct keys.

## Scope

The model begins with decoded [PriceData fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/InnerObjectFormats.cpp#L126-L133). It assumes currency and integer field widths for correspondence with the release. For scale, absence contributes zero to the bound check. An explicitly encoded default can be rejected earlier by [template validation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L164-L178). The list proofs do not establish wire decoding, C++ execution equivalence, ledger lookup, transaction authorization, time checks, balance sufficiency or directory changes. The concrete examples use synthetic data.
