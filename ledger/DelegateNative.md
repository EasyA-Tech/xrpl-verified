# Delegation decisions against extracted release code

The [offline comparison](delegate-test/delegate_native.py) matched Lean on **10,311 distinct synthetic cases** at both `-O0` and `-O2`. The [report](evidence/delegate.log) records phase results, counts, controls and SHA-256 digests of the input and output streams. The [Lean fixture](delegate-test/DelegateFixture.lean) and the [C++ adapter](delegate-test/delegate.cpp.in) read identical numeric observations.

| Case group | Inputs | Observations compared |
|---|---:|---|
| DelegateSet | 1,125 | Type-specific preflight, preclaim, application, retained fields and owner count change |
| Direct application and direct deletion | 46 + 40 | Independent results for missing data, directory outcomes and one- or two-page records |
| Registry | 492 | Delegability, whole transaction decoding and granular target under four amendment settings |
| Permission query | 5,830 | Whole permission, granular set, flag and field checks, return codes and semantic callback invocation |
| Payment | 2,250 | Extracted payment-specific semantics and complete permission decision |
| TrustSet | 528 | Extracted trust-line semantics and complete permission decision |

Of the 1,125 DelegateSet inputs, 574 passed type-specific preflight and 487 passed preclaim. The 431 successful applications produced 191 creations, 228 replacements and 12 deletions. The runner separately checks the retained owner count against row presence, preserved page and sponsor fields on replacement, and the resulting permission order.

## Source correspondence

The runner verifies the digests of nineteen release files before inserting sections into a temporary build.

* [DelegateSet](proofs/DelegateSet.lean) is compared with [the three type-specific methods and deletion helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/delegate/DelegateSet.cpp#L24-L182). Inputs exercise duplicates, self-authorization, the [ten-item bound](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L480), missing accounts, pseudo-accounts, replacement, directory outcomes and reserve results. Skipped phases use 999. The direct calls are marked separately because some start from states excluded by earlier checks.
* [DelegateRegistry](proofs/DelegateRegistry.lean) is compared with [the release table constructor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Permissions.cpp#L30-L116) and [permission decoding and eligibility](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Permissions.cpp#L196-L274). The temporary build expands the [transaction declarations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro) and [granular declarations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/permissions.macro). The four settings enable no transaction amendments, all of them, MPTokensV1 alone or Sponsor alone. With all enabled the comparison recognizes 57 whole and twelve granular permissions. These settings are hypothetical.
* [DelegateUtils](proofs/DelegateUtils.lean) is compared with [row lookups](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/delegate/DelegateUtils.cpp#L13-L50), [the sandbox](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Permissions.cpp#L276-L311), [checkPermission](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L441-L469) and [invokeCheckPermission](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/Transactor.h#L357-L385). Each granular family is exercised with every subset of its grants, all 32 individual flag bits and all individual fields in the common and granular templates. Held permissions are sorted before comparison. Generic queries supply a semantic verdict and observe whether the callback ran.
* [DelegatePayment](proofs/DelegatePayment.lean) and [DelegateTrust](proofs/DelegateTrust.lean) use the corresponding extracted [Payment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L297-L382) and [TrustSet](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/token/TrustSet.cpp#L125-L153) callbacks. These groups compare each callback directly and then through the full permission decision. The two may disagree by design. Whole permission takes precedence and a failed field or flag check stops before semantics. The report groups the pair as `semantic/dispatch`.
* The numeric adapter uses the release [comparability test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L90-L110), [equality, order and negation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1055-L1108) and [derived comparisons](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L645-L655). The payment set includes both endpoint orientations, XRP, MPT and IOU shapes, absent and distinct SendMax, sign and exponent differences, equality with the oriented balance, a one-unit mantissa difference and both settings of fixCleanup3_4_0. TrustSet tests vary the existing limit, currency, flags and quality fields.

## Controls and replay

Each control changes a single operation in a temporary C++ build. The runner requires a difference from the Lean result stream and checks its size against the recorded count.

| Control | Cases changed |
|---|---:|
| Reject exactly ten permissions | 24 |
| Store the owner page in place of the destination page | 190 |
| Omit sponsor assignment | 4 |
| Decrease the owner count by zero | 24 |
| Intersect flags starting from zero | 175 |
| Require every held permission to contain each field | 1,115 |
| Replace semantic dispatch with a denial | 1,848 |
| Deny unchanged trust-line limits | 156 |
| Require strict inequality at the payment balance boundary | 72 |

From the package root with Python 3.10 or later, Lean 4.19.0 and a C++23 compiler supporting `std::format` and `std::ranges`, run

~~~sh
python3 -B delegate-test/delegate_native.py
~~~

The default uses the source archive and builds the Lean imports in temporary storage. The optional `--lean-path` accepts compiled imports. Use `--release` for a pinned checkout and `--cxx` or `--lean` for explicit executables. The default compiler is `clang++`.

## Limits

The adapter supplies typed observations of one delegation row, numeric accounts, a line, directory outcomes and sponsor and reserve facts. It implements field membership with packed [field codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L43-L119) from [SField declarations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro) including [common fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/TxFormats.cpp#L12-L38). It supplies feature identities as distinct labels and simplified amount storage, asset equality, sign tests and ledger lookups. It omits the constructor's startup cross-check against complete transaction templates. The Lean registry proves its own template membership result.

Some observations are intentionally outside a reachable ledger state. For example, a direct method can see a missing owner and a synthetic trust-line amount can use a different currency. The comparison projects the previous row and zero owner change on failed writes. These finite checks do not establish C++ equivalence, wire parsing, signatures, generic admission, sponsor accounting, physical directory edits, payment execution or publication.
