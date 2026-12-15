# Native escrow ledger edits

[EscrowLedger.lean](proofs/EscrowLedger.lean) connects the [transaction gates](EscrowRules.md) to projected account rows, locked XRP, directory links and account-based deposit approvals. `create` and `settle` return an integer result and the state to use after this part of processing.

## Creating a lock

The [stored template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L339-L357) includes the creator, destination, amount, optional condition, times and tags. The [creation code](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCreate.cpp#L356-L404) copies these fields and stores the sequence proxy value when fixIncludeKeyletFields is enabled. It requests an owner page first, then a destination page for distinct endpoints. A self-escrow has one link. Page zero is a valid number. `record` models these fields and leaves previous-transaction references outside the projection.

A successful [XRP lock](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCreate.cpp#L419-L441) subtracts the full amount and adds [one owner unit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/EscrowHelpers.h#L587-L601). `create_ok` characterizes the gates. `create_effect` establishes the linked object, preserved unrelated records, a positive locked amount, exact debit and remaining reserve. `lock_accounting` proves `Accounting.accepts` for the lock and validates the resulting projected account when the initial row is valid and its owner count has room for the increment.

## Finishing or refunding

`finish_ok` characterizes a successful release to the recorded recipient. `cancel_ok` and `cancel_actor` show that cancellation refunds the creator independently of the submitter after the time gate. This is the transaction-specific rule. Submitters still need to pass the common transaction checks.

The model removes the [owner link and any recorded destination link](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L389-L415). `clears` proves these removals, object deletion and preservation of other keys. The [recipient credit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L417-L433), [late owner-count branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L475-L485), [refund](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L110-L128) and [cancel cleanup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L167-L176) are reflected by `released`. `release_order` proves that balance credit and owner decrement commute, including when they affect the same account. `release_accounting` checks the release against the XRP invariant projection under positivity, recipient validity and the supply cap.

## Result bounds and assumptions

`create_codes`, `finish_codes` and `cancel_codes` prove the following upper bounds for this fragment. The numbers follow the [malformed and failure enums](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L73-L176) and [claim enum](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L292-L325).

| Operation | Possible result codes in the model |
| --- | --- |
| Create | 0, -298, -296, -299, 124, 139, -192, 141, 129, 143, 121 |
| Finish | 0, -299, 138, 139, 124, 146, -195 |
| Cancel | 0, 138, 139, -195 |

`commit` discards proposed escrow edits on nonzero outcomes. `settle_failure` proves state equality for a failed terminal operation, including a missing object. This models transaction-specific atomicity. Common fee-only resets, sequence consumption and metadata can have independent effects.

The interpretation assumes fresh creation keys, accurate directory insertion results and a directory projection where matching page locators guarantee removable links. Moving or allocating actual directory pages is outside the proof. So are the C++ sandbox, SHAMap writes, threaded metadata, account deletion, credential lists, contract execution, non-XRP currencies, sponsorship and low-level overflow. The owner must exist when cancelling. A successful real deletion requires a previously counted object. Natural number arithmetic saturates when decrementing zero. [EscrowTrace](EscrowTrace.md) derives continued owner existence from a consistency predicate.
