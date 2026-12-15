# Single use and conservation for native checks

[CheckTrace.lean](proofs/CheckTrace.lean) composes the three [check actions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L215-L245) over arbitrary finite lists using the [projected ledger](CheckLedger.md). The model counts successful outcomes. Failed attempts leave the projected state unchanged.

## Lifecycle results

- `conservation` proves, for every check ID, that initial presence plus successful creates equals final presence plus successful cashes plus successful cancellations. Presence is zero or one. Its `Fresh` hypothesis asks only that a successful create writes into an empty check slot.
- `single_use` and `exclusive` show that one key cannot be cashed twice, cancelled twice or both cashed and cancelled. The stronger `Unique` hypothesis requires all attempted create keys to be distinct and absent initially. It also constrains failed creates. `fresh_of_unique` derives freshness throughout execution. `no_new_checks` gives the exact consumption equation on lists containing only cash and cancel operations.
- `missing_after` proves the very next well-formed cash request and cancel attempt for that key both return 140 after a successful close. The release removes the entry on [cash](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCash.cpp#L608-L640) and [cancellation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCancel.cpp#L75-L105).
- `undo` and `cancel_after_create` prove exact equality of the projected ledger after a successful creation followed immediately by a permitted creator cancellation, provided the slot and both directory locators were initially empty. Common fees, sequences, threading and physical directory layout are outside that equality.
- `trace_total` preserves the sum of drops over any duplicate-free account roster covering both parties to each successful cash. No key uniqueness premise is needed for this balance result. Missing accounts contribute zero. The sum concerns only the check-specific [balance changes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/TokenHelpers.cpp#L1632-L1671).

## Checked examples

The Lean kernel checks five small witnesses with a fixed nonzero mock key, synthetic accounts and an illustrative fee schedule. The source starts with 151 drops before the common fee and 149 afterwards. A base reserve of 100 and increment of 50 allow a check with SendMax 80. Its post-create account has one owner entry.

| Scenario | Result |
| --- | --- |
| Exact demand of 51 | 101 during preclaim |
| Exact demand of 50 | 104 during application |
| Exact demand of 49 | Success without an explicit delivered-amount hook |
| Minimum demand of 30 | Success with delivery 49 and balances 100 and 149 |
| Outsider cancellation at parent time 99, expiration 100 | 139 |
| At parent time 100 | Cash returns 148 and outsider cancellation succeeds on the same starting ledger |

`race_witness` composes a creation, a rejected outsider, an unfunded cash attempt, a successful minimum cash and a late cancel attempt. Exactly one cash succeeds and the check is gone. These examples exercise the Lean definitions. They use no live account or validator.

## Integration

Import `CheckTrace` after `CheckRules` and `CheckLedger`. Supply a hash function, projection of the initial ledger and typed actions. `run` returns the committed projected outcome for one action. `final` and `count` compute the final ledger and per-key success counts. The trace allows arbitrary context values, so reachability under ledger times, transaction validation, fee debits and actual [key derivation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L373-L377) must be established by the caller.
