# ValidLoan

The [24th protocol finalizer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/invariants/InvariantCheck.h#L456-L481) in XRPLF/rippled 3.5.0 inspects changes to [Loan entries of type 137](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L563-L584). [InvariantLoan.lean](proofs/InvariantLoan.lean) implements the decision as `InvariantLoan.check r tx rc rows`. The theorem `check_iff` proves equivalence to `∀ x ∈ rows, InvariantLoan.Good r tx rc x` for all lists, transaction types, results and amendment snapshots in the model.

## What each row supplies

A `Row` pairs the SHAMap key and [InvariantCleanup.Event](proofs/InvariantCleanup.lean) with shared [FieldPolicy.Fields](proofs/FieldPolicy.lean) and loan-specific observations. `shared` preserves exactly the old and new trees used by the immutable-field check. Numeric codes and lookup keys in those trees must represent their unsigned values at the declared width. Signed loan scale uses a 32-bit two's-complement field. The model uses zero for absent defaulted counters, amounts and due dates. Required fields must be readable. Eliding malformed inputs or exceptions by defaulting a required field is outside the release correspondence.

The extra observations supply typed broker and vault lookups, the vault asset class, and the number operations described below. `resolve_iff` identifies the two dependent reads from `sfLoanBrokerID` to `sfVaultID`. The model assumes they represent the same tentative view throughout an attempt. It does not prove the storage lookup or key derivation.

## Callback selection and transaction guards

The [visit and finalization loops](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/LoanInvariant.cpp#L26-L64) collect nondeleted terminal Loans and erased prior Loans separately. The terminal image still exists on [an erase](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L83-L109). `classified` and `selection` prove the vector order and `selected_iff` gives the exact membership criterion.

| Condition | Without LendingProtocolV1_1 | With LendingProtocolV1_1 |
| --- | --- | --- |
| Nondeleted terminal Loan | Run base checks | Run base and additional checks |
| Deleted prior Loan | Append to the end of the base-check list | Require [LoanDelete, type 81](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L996-L1002), skip entry checks |
| Creation | No type restriction in this check | Require [LoanSet, type 80](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L967-L975) |
| Existing Loan's overpayment flag | Must remain unchanged | Enforced separately by the immutable-field check when active |
| Live broker and vault | The successful creation test only inspects a resolved pair | Both required on each retained Loan |

These are rules of this finalizer. The code reads `featureLendingProtocolV1_1` directly. It has no blanket early return based on the base lending amendment. The creation and deletion type guards apply regardless of the result code. `separate` rules out including both events in a passing modern invocation.

### Dates and payoff

On creation with result zero, the [closed-ended vault check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/LoanInvariant.cpp#L65-L95) applies to a resolved [closed-ended kind](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/VaultHelpers.cpp#L106-L112). It requires

`StartDate + PaymentInterval × PaymentRemaining + 60 ≤ RedemptionDate`.

The [buffer is 60 seconds](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L357-L382). Equality passes. [LoanSchedule.lean](proofs/LoanSchedule.lean) proves the 64-bit calculation agrees with natural-number arithmetic for every combination of the three [32-bit input fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L102-L107), including their maxima.

The [payoff and sign checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/LoanInvariant.cpp#L97-L154) require zero payments remaining exactly when principal, total value and management fee outstanding are all zero. Those three fields plus service, late-payment and close-payment fees must be nonnegative. Periodic payment remains strictly positive even after payoff. In the modern branch a zero remaining count also requires a zero next due date.

### Flags, interest and payment progress

The [three flag masks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L205-L207) are proved equivalent to zero-based bits 16–18. Under the [additional modern rules](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/LoanInvariant.cpp#L155-L208), only [LoanManage, type 82](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L1008-L1018) or [LoanPay, type 84](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L1024-L1032) may change impairment on an existing retained Loan. Only LoanManage may change default status. Preventing a default from being cleared requires the separate [immutable-field check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1310-L1355) and its [base amendment gate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1280-L1289).

[LoanValues.lean](proofs/LoanValues.lean) treats `STNumber` values as signed observations on a common scale per row. `Numbers.decode` maps a supplied field identity to the observed value. `subtract` models the two ordered, potentially rounded [Number subtractions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/Number.h#L778-L798). `quantum` returns the nonnegative magnitude of the observed tolerance for the signed loan scale. The [interest comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/LoanInvariant.cpp#L210-L228) accepts a result at least zero for [XRP or MPT](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L132-L138), or at least minus one observed unit for a non-native Issue. `exact_margin` derives the ordinary principal-plus-management bound when subtraction is exact. `error_bound` gives a conditional bound with an explicit rounding error. The model does not derive the error or implement [general decimal normalization and rounding](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/basics/Number.cpp#L920-L1128). Defaults for these observations are suitable only where they match the actual field and arithmetic results.

On a [successful modern LoanPay](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/LoanInvariant.cpp#L230-L286) the `successful_pay` theorem gives two cases. A final payoff has all three balances and the next due date zero. Otherwise neither principal nor total grows, at least one decreases, the remaining count falls strictly and the due date advances by a positive multiple of a positive interval. `advances_iff` proves this last characterization from the guarded unsigned subtraction and remainder test. The source does not require the multiple to equal the drop in the remaining count.

## Histories and limitations

[LoanHistory.lean](proofs/LoanHistory.lean) links the two checks over the same rows for edits to one key. Its history fixes the rules and carries each retained terminal tree into the next prior tree. With the base and V1_1 gates active, overpayment is stable, default persists, and a default change requires a LoanManage step. For a history of successful LoanPay edits ending with payments outstanding, `remaining_budget` bounds its length by both the original count and the available 32-bit due-date range. `preserve_window` carries the creation bound through such payment histories, including a final payoff, against the **original** redemption date.

This is conditional reasoning over supplied histories. It does not establish that these edits occur, that other transaction types reduce the remaining count, or that a loan will be repaid. Whole-transaction execution, journal generation, view consistency, `STNumber` decoding, amendment activation in a particular ledger and C++ compiler correctness require separate evidence.

## Optional native comparison

The [loan test](loan-test/loan_native.py) needs Python 3.10 or later, Lean 4.19.0 and a C++20 compiler. From the package root, the following command uses the bundled source archive and compiles the Lean imports in a temporary directory. It does not require a running node.

```sh
python3 -B loan-test/loan_native.py --lean lean --cxx clang++
```

To reuse a matching Lean build, set `LEAN` to its Lean executable and `COMPILED_MODULE_DIR` to the directory containing `InvariantLoan.olean` and its imports.

```sh
python3 -B loan-test/loan_native.py --lean "$LEAN" --lean-path "$COMPILED_MODULE_DIR"
```

Use `--proof-dir PATH` to build from a different copy of the package proofs. Use `--archive PATH` or `--release PATH` to select an archive or checkout. The runner verifies the digest of the pinned `LoanInvariant.cpp` and inserts its two methods unchanged into [the adapter](loan-test/loan.cpp.in). [The Lean fixture](loan-test/LoanFixture.lean) applies the same one-row synthetic inputs to `InvariantLoan.check`. The test uses small signed integers at scale zero, synthetic flags and fields, and simulated lookups. It excludes general `Number` rounding, wire decoding, and execution of the whole server.

The expected comparison has 10,860 matching verdicts, including 5,946 passes and 4,914 rejections. A separate control executable treats an exact 60-second buffer as a failure. That deliberate change produces 557 expected disagreements at the boundary. The runner checks the case and verdict digests as well as these counts, prints JSON on success, and exits unsuccessfully on a discrepancy.

