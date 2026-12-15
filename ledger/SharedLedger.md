# Shared account and directory projections

[SharedLedger.lean](proofs/SharedLedger.lean) joins the typed native [Check](CheckLedger.md) and [Escrow](EscrowLedger.md) models. A single `Ledger` contains accounts, checks, escrows, owner-directory page locators and deposit approvals. An action uses the actual preceding projected balances and owner counts, including changes by the other transaction family.

`checksView` and `escrowView` read the corresponding transaction inputs. `setChecks` and `setEscrows` merge the results back into shared storage. The index and condition hashes are the two functions in `EscrowTrace.Scheme`.

- `check_run` and `escrow_run` prove that each selected projection is definitionally the result of running the original transaction model. `same_checks` and `same_escrows` show the other object table stays unchanged.
- `unchanged` proves that every failed transaction-specific operation leaves the entire projected ledger unchanged.
- `append` splits a mixed execution into any prefix and suffix. `check_trace` and `escrow_trace` recover the original execution for a homogeneous list.

The shared storage matters because the release charges [check creation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCreate.cpp#L187-L205) and [escrow creation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCreate.cpp#L309-L345) against the same source account’s reserve. Both [checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/check/CheckCreate.cpp#L224-L257) and [escrows](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCreate.cpp#L384-L404) use owner directories.

Use [SharedOwners](SharedOwners.md) for conditions under which the two tables stay disjoint at every key and the shared owner count stays consistent. The projection retains both models’ limits. Directory insertion outcomes come from the caller, table slots require freshness checks for a real ledger interpretation, and common processing, fee debits, signature checks, serialization and SHAMap writes are outside this execution.
