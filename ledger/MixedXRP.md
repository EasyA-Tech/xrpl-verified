# XRP conservation across transaction families

[How the journal is derived from successive XRP states](JointJournal.md)

[Shared state](proofs/NativeMix.lean) · [Account removal](proofs/NativeErase.lean) · [Mixed histories](proofs/NativeMoves.lean) · [Worked example](proofs/NativeExample.lean) · [Supply and fees](proofs/NativeSupply.lean)

**Theorem.** Take any finite history of the modeled edits on the same account map. Include each affected account and storage slot exactly once in the appropriate list. Then the sum of final account balances, final escrow amounts, unpaid channel balances and recorded fees equals the initial sum of the same three stores. Every recorded fee is nonnegative. The stored total stays unchanged exactly when all the recorded fees are zero.

A Check is a payment instruction. Its face value contributes nothing to this total. An escrow holds XRP while it exists. A channel holds its funding less the cumulative balance already paid. This distinction matters in a history that uses the same funds in several transaction types.

## A checked example

[NativeExample.effects](proofs/NativeExample.lean) computes the rows below in Lean. The two accounts start with 450 drops between them. A channel funded with 100 has already paid 30, so the initial watched XRP total is 520. The full key comparison is checked by `one_channel`. A single illustrative fee edit deducts two drops.

| After operation | Sender | Recipient | In escrow | Unpaid in channel | Sender owner count | Stored XRP |
|---|---:|---:|---:|---:|---:|---:|
| Opening state | 350 | 100 | 0 | 70 | 1 | 520 |
| Lock 80 in escrow | 270 | 100 | 80 | 70 | 2 | 520 |
| Issue an 80-drop Check | 270 | 100 | 80 | 70 | 3 | 520 |
| Deduct two drops | 268 | 100 | 80 | 70 | 3 | 518 |
| Cash the Check | 188 | 180 | 80 | 70 | 2 | 518 |
| Raise the channel payout from 30 to 80 | 188 | 230 | 80 | 20 | 2 | 518 |
| Finish escrow | 188 | 310 | 0 | 20 | 1 | 518 |
| Recipient closes the channel | 208 | 310 | 0 | 0 | 0 | 518 |

`trace` proves that the seven edits form a permitted path. `conserved` applies the general accounting result to it. The owner initiates the channel payout. The recipient then closes without requesting more. The example uses synthetic namespace keys, a test fingerprint function, supplied authorization observations and post-common-processing effects. It does not contain a valid sequence of signed network transactions or a fee estimate for those transactions.

## Which changes the proof admits

[NativeMix.World](proofs/NativeMix.lean) extends the [shared Check and escrow ledger](SharedLedger.md) with a channel lookup. The common account rows are the seven required fields from [RootCodec](RootCodec.md). A roster tracks a list of accounts and a list of keys, each without duplicates. The same keys are inspected in the two lock tables. Physical slot exclusivity and the actual accounts behind the reads remain important when interpreting this projection.

| Edit in `NativeMoves.Move` | Requirement and effect |
|---|---|
| Check or escrow | Invoke the actual [shared model](SharedLedger.md). Successful cashing covers both parties. Escrow creation needs a fresh watched key and a watched source. Release covers the key and existing payee. [Owner-count safety](SharedOwners.md) has a separate set of premises for interleavings of these two families. |
| Channel | Read two distinct existing rows and the slot derived from the offer. Match the operation's channel ID and the slot, or require a fresh slot for a creation. Invoke [channel dispatch](Channels.md) on the projected book. Install the resulting owner balance, owner count, recipient balance and channel. The book must initially be sound and an accepted creation must have enough cash after fees. |
| Direct payment | A matching `Pipeline.Applied` witness supplies a valid packet, projected accounts, gated payment and its abstract journal. Use [the actual row formulas](RootEffects.md) to update the two rows, including sequencing and threading. Charge the packet fee. |
| Payment fee only | A matching [ordinary reset](FeeOnly.md) witness supplies the capped charge and the sender projection. The updated sender uses that charge. |
| TicketCreate | Require a valid matching initial account row and use [the sender result](TicketFee.md) of the issuance attempt. The associated ticket inventory and other context are supplied at that step. Only the sender's required row enters this shared projection. |
| AccountDelete | Require a successful, [consistent deletion](AccountDelete.md) and matching post-charge, post-cleanup balances and flags. Remove the source and transfer its entire remainder to the distinct destination. The proof keeps the beneficiary's resulting balance and flags. Directory and sponsorship effects must be dealt with outside this edit. |
| Separate fee or rejection | A separate fee is a nonnegative, affordable debit below the accounting cap. Rejection leaves the projected world unchanged. Common fees for Check, escrow, channel and deletion operations need their own edits when applicable. |

The payment witnesses do not require an identification of their entire abstract trees with the shared world. The matched account projections are the inputs used for this balance result. Calls across a history must be supplied with the correct rules, authorization, snapshots, storage keys, external assets and fees. The balance theorem alone establishes neither global consistency of those inputs nor a general owner-count invariant. No rule permits an unrelated change in a watched balance. These local proofs do not derive every edit or the number of fee charges from the server.

## From individual edits to a header

1. `NativeMoves.ledger` proves the balance equation for each constructor. `accounting` chains those equations over any finite `Path`. `flat` identifies when no XRP left the watched stores.
2. `actual_batch` applies [the four-mode Batch theorem](BatchExecution.md) to a witnessed outer result. When the inner batch merges, only retained steps on the attempted prefix require path witnesses. If no merge occurs, none is required for the inner effects. Fee increments are staged with the other edits, so rollback discards those increments as well. The companion theorem `outer_and_batch` uses the stronger assumption that every retained transition of the engine has a witness, even on unreachable inputs.
3. `NativeSupply.header` starts with a parent header equal to the watched balance plus a fixed nonnegative remainder for everything outside the model. It assumes the parent is within the XRP cap and the watched stores finish nonnegative. Checked signed 64-bit accumulation and subtraction then succeed. A child header matches the new stores plus that same remainder exactly when the child drop count plus recorded fees equals the parent drop count.
4. `nesting` allows any binary grouping of the same fee list in the same order. The proof derives the bounds for the intermediate sums. It models [transaction accumulation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L596-L600), [transfer to the next view](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L40-L46), [open-view forwarding](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/OpenView.cpp#L266-L272), [raw accumulation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/RawStateTable.cpp#L385-L389), [raw application](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/RawStateTable.cpp#L169-L175) and [the ledger's final deduction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/Ledger.h#L236-L240).

The result checks an arithmetic condition on the header. [The restricted payment close proof](Validation.md) builds the child state and roots for its own profile. No theorem yet constructs a complete mixed child from raw packets or shows that the actual view stack, metadata, invariants, rollback and databases implement each edit exactly once.
