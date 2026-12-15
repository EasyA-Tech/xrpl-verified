# Native XRP checks and decision order

[CheckRules.lean](proofs/CheckRules.lean) defines the transaction-specific gates for the ordinary, unsponsored XRP branches of CheckCreate, CheckCash and CheckCancel. [CheckLedger](CheckLedger.md) connects these gates to typed edits. [CheckTrace](CheckTrace.md) covers their composition.

## Inputs and identity

The [transaction definitions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L215-L245) assign codes 16, 17 and 18. A `Draft` projects the creator, recipient, sequence proxy value, SendMax and optional tags, invoice ID and expiration. A `Check` adds the two directory page numbers in the [ledger template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L38-L55). Previous transaction references are outside this projection.

The key input is 26 bytes. It concatenates [namespace C](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L98-L102) as a [big-endian uint16](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L130-L135), the twenty-byte account ID and the [four-byte sequence or ticket value](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L373-L377). `input_unique` proves injectivity within these widths. `collision` turns an equal key for distinct input pairs into a collision of the supplied hash. The release uses SHA-512Half. No hash injectivity is assumed.

## Branches

The definitions return the first applicable code. `create_flight`, `create_claim`, `create_apply`, `cash_flight`, `cash_claim`, `cash_apply` and `cancel_permission` characterize success in both directions.

| Source stage | Failures in evaluation order |
| --- | --- |
| [Create preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCreate.cpp#L33-L75) | Self -275, illegal SendMax -298, explicit zero expiration -296 |
| [Create preclaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCreate.cpp#L77-L107) and [expiry](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCreate.cpp#L178-L184) | Missing recipient 124, disallowed incoming check or pseudo-account 139, missing required tag 143, expired 148 |
| [Create application](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCreate.cpp#L187-L257) | Missing creator -192, insufficient pre-fee reserve 141, missing destination or owner directory page 121 |
| [Cash preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCash.cpp#L43-L86) | Zero ID with fixCleanup3_3_0 or wrong field count -299, illegal amount -298 |
| [Cash preclaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCash.cpp#L88-L198) | Missing check 140, actor differs from recipient 139, self-check 144, missing account 140, required tag absent on the check 143, expired 148, demand exceeds SendMax or available funds 101 |
| [Cash application](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCash.cpp#L297-L381) and [cleanup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCash.cpp#L608-L640) | Missing entry or participant at the defensive recheck 105, insufficient released liquidity 104, directory failure -195 |
| [Cancel](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCancel.cpp#L23-L105) | Zero ID with fixCleanup3_3_0 -299, missing check 140, unauthorized before expiry 139, directory failure -195 |

The release defines [malformed and failure codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L73-L176) and [claim codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L292-L325). `legal_iff` connects the [native cap](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L69-L74) and [network legality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L615-L619) plus positivity to `NativeWire.legal false`. The [destination flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L137-L149) use masks 0x00020000 and 0x08000000. The pseudo-account test enters as a Boolean supplied from outside the projected row.

## Expiration and liquidity

The [inclusive default](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/View.h#L63-L74) for [hasExpired](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L53-L68) compares the parent close time against the optional expiration. At equality the recipient cannot cash the check and anyone can cancel it, subject to other gates. An absent expiration never expires. `outsider_cancel` and `cannot_cash_expired` formalize that boundary.

For ordinary accounts, let R(n) be [base reserve plus n increments](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Fees.h#L99-L109), B the balance and n the owner count. The [accountFunds path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/TokenHelpers.cpp#L501-L539) uses [XRP holdings](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/TokenHelpers.cpp#L368-L382) from [xrpLiquid](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/AccountRootHelpers.cpp#L268-L298).

- Preclaim compares demand against `max(0, B − R(n)) + increment`.
- Application compares against `max(0, B − R(n−1))`.
- For n positive, `release_le` bounds the latter by the former. `funded_equal` proves equality when B covers R(n). `shortfall_window` exactly characterizes the discrepancy for a positive demand D with fixed balances. The first test passes and the second fails precisely when D is at most one increment and B is below D + R(n−1).
- Exact Amount fixes the transfer. For a successful DeliverMin, `minimum_exact` and `maximal` give the largest value allowed by both SendMax and released liquidity. Only this native branch calls the delivered-amount hook. `reserve_after` proves that a successful cash leaves the reduced reserve covered.

These are mathematical integer calculations. C++ correspondence assumes representable arithmetic, ordinary account counts, no sponsorship, no effective hook adjustments, stable source balances and correctly decoded native amounts. Issued currencies, MPTs, currency mismatches and their amendment branches are outside the model.
