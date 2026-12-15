# Accounting for payments across the state tree

[The 21 theorems in Roster.lean](proofs/Roster.lean) read the starting and ending balances from the two state trees of [Pipeline.lean](proofs/Pipeline.lean). For any successful finite execution of this direct XRP payment model, let **participants** contain each source and destination key exactly once. Keys may send or receive repeatedly, including in both roles.

**Final balances of participants + all fees = starting balances of participants.** The fees cannot exceed this starting sum. The proof constructs the participant list from successfully decoded packets. It derives the accounting result from tree lookups, including the fact that each payment leaves unrelated keys unchanged.

## Results

| Scope | Statements |
| --- | --- |
| One key | `step_balance` and `trace_balance` give its ending balance in drops. Add each amount received and subtract each amount sent plus its sender fee. |
| Any duplicate-free list of keys | `step_subtotal` and `trace_subtotal` count the destination credit whenever its key is selected and the source debit whenever its key is selected. This includes transfers across the boundary of the selection. |
| A list covering both parties of every payment | `step_conserves` and `trace_conserves` cancel each amount between its two keys. `trace_supply_gap` proves that the header supply minus the selected total stays constant. Equality at the start implies equality at the end. |
| Exactly the keys that participated | `participants_mem` and `participants_nodup` prove membership and uniqueness. `participants_conserve` gives the fee equation without requiring the caller to supply a list. `participant_fees_bounded` proves the upper bound on total fees. |

The sum assigns zero to keys for which `readAt` returns no account. `trace_domain_and_nonnegative` proves that readability is preserved in both directions and any initially nonnegative balance stays nonnegative. `participant_before` proves that **every participating key starts with a readable account and a nonnegative balance**. Its first payment requires both properties, and the prior payments leave that key untouched. Thus the zero convention cannot hide a missing participant.

## Assumptions and scope

These results require a canonical initial tree and `CodecOK` for one fixed policy. Its encoder and decoder must recover each projected account at its own key and reproduce all successfully decoded input bytes. The proofs use exact integer arithmetic. They cover only successful `Pipeline.execute` runs, including the empty run. The policy supplies the key function, signature check and ledger-dependent checks. Distinctness of each payment's two keys is enforced by the model. Identity across transactions is measured by tree key.

The modeled balance changes follow the release's [source-paid fee](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L989-L1008) and [direct transfer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L796-L876). The supply equation uses the [closed-ledger burn](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1827) and [header deduction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/Ledger.h#L237-L240). The storage correspondence is limited to the [two-account projection](AccountJournal.md).

Keys outside the selection may hold XRP. The [wider accounting model](Accounting.md) also includes other stores such as escrow and channel funds. The header gap can therefore be nonzero. No theorem here establishes a complete inventory of native funds, implementation equivalence, or coverage of account creation, deletion, failed payments, sponsored fees or payment paths.
