# Payment admission comparison

The [offline runner](paymentcheck-test/paymentcheck_native.py) compared [ApplyPaymentFlight](proofs/ApplyPaymentFlight.lean) and [ApplyPaymentClaim](proofs/ApplyPaymentClaim.lean) against the pinned C++ implementation. The [Lean fixture](paymentcheck-test/PaymentCheckFixture.lean) and [C++ adapter](paymentcheck-test/paymentcheck.cpp.in) agreed for **37,862 cases** at `-O0` and `-O2`. The [log](evidence/paymentcheck.log) records the case and output hashes, return code counts and 26 negative controls.

Each row checks five results independently. They are the maximum XRP spend, extra feature gate, flag mask, type-specific preflight code and type-specific preclaim code. Preclaim runs even if preflight rejects the input, allowing checks of individual stages. Of these synthetic rows, 9,802 passed all four admission conditions, including application of the flag mask. This count does not imply that normal transaction processing would admit those rows.

| Group | Cases | Compared behavior |
|---|---:|---|
| Assets and flags | 10,240 | XRP, IOUs, MPTs, issuer distinctions, self-payments, destination paths, sponsorship and token activation |
| Amounts | 720 | Signed amounts, missing destination, the 10¹⁷ drop limit, and SendMax |
| DeliverMin | 4,006 | Partial payment, comparison, asset equality, nonpositive amounts and cap |
| Features | 4,224 | Credential and domain presence, zero domain and activation combinations |
| Opening | 3,072 | Destination creation, reserve, sponsorship, tags, partial payments, open and inner batch ledgers |
| Limits | 3,072 | Path count, length and empty element boundaries, ordering against credential rejection |
| Credential | 2,160 | Missing and empty ID lists, duplicates, zero IDs, ownership, acceptance and missing records |
| Domain | 10,368 | Two requirements for each side, owner exception, expired and unaccepted records, equality at close time |

## Source and limits

The runner pins twelve files. It extracts [maximum spend, feature checks, mask and preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L49-L295), [preclaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L384-L525), [path limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/transactors/payment/Payment.h#L21-L25), [path canonicality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STPathSet.h#L682-L692), [amount legality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L615-L619), [amount comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1055-L1094), [asset predicates](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L269-L305), [expiration](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L38-L45), [credential checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L131-L247) and [legacy domain membership](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/PermissionedDEXHelpers.cpp#L21-L54). The adapter expands the [payment flag definitions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L103-L108) into constants, using the universal mask and the four payment flags with zero adjustment.

The two fixtures construct typed synthetic transactions and ledger reads. Numeric identifiers preserve the tested equality and zero relations. Paths expose lengths and presence of an element field. Credential selection uses either an explicit ID or the account and one of two issuer/type pairs. Close time is 100, with expiration at 99, 100 or absent. The profile excludes the legacy membership assertion on a zero domain with cleanup 3.2 enabled. Some generated rows combine fields or features that normal callers would reject earlier.

This comparison covers the selected methods on these inputs. It does not execute wire decoding, common transactor checks, signature verification, cryptographic key derivation, delegate semantics, actual storage or the subsequent application step. Logging and typed view plumbing are substitutes. Finite agreement leaves general C++ equivalence unproved.

## Negative controls

Each temporary build changes one branch or calculation. The runner requires the exact discrepancy count.

| Change | Results changed |
|---|---:|
| Ignore SendMax in the spending bound | 4,633 |
| Skip the credential activation check | 1,200 |
| Use the general payment mask for every asset | 3,552 |
| Skip MPT v1 activation | 1,216 |
| Skip sponsor activation | 3,328 |
| Allow a zero domain | 320 |
| Skip destination token identity check | 692 |
| Exclude equality at the native amount limit | 65 |
| Allow a missing destination | 210 |
| Allow zero SendMax | 48 |
| Skip the bad asset check under MPT v2 | 1,808 |
| Require full asset identity for self-payment | 66 |
| Reject equal DeliverMin | 25 |
| Accept an empty path element | 288 |
| Use the open-ledger partial payment code inside batches | 32 |
| Require more than the reserve | 44 |
| Skip the tag check | 912 |
| Reject six paths | 360 |
| Reject eight elements | 240 |
| Ignore repeated IDs | 240 |
| Allow a zero credential ID | 360 |
| Ignore credential acceptance | 152 |
| Ignore owner membership | 256 |
| Require a live credential at preclaim | 1,488 |
| Expire at equality | 927 |
| Accept expired credentials on legacy membership | 833 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 paymentcheck-test/paymentcheck_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
