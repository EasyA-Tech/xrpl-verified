# Final application, resets and oversized metadata

The [compiled caller](machine/operator_apply.elf) contains six return-value projections of the [last part of Transactor::operator()](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1717-L1834). Those projections cover the final result code, the applied flag, the number of apply attempts, the retained branch, a metadata indicator and the staged burn on applied outcomes. This is a proof about the compiled adapter under its interface assumptions. Several callees are represented by their observable results.

## Release code and interface assumptions

[The builder](machine/operator_apply.py) inserts the result-selection block, [resetToFeeClaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1484-L1499), [ApplyResult and isTecClaimHardFail](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/applySteps.h#L25-L45), [flag values](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/ApplyView.h#L28-L54) and the [5,200-item limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L56) into the [adapter](machine/operator_apply.cpp.in). It uses the release TER definitions. Logging, the debug serialization round trip, rule guard, trap hooks and assertion behavior are outside the contract. The C++23 build uses optimization level 2, disabled assertions and `-fwrapv`.

The argument order is observation word, journal size, preclaim result, local result, fee word and spendable-limit word. Size is unsigned 32-bit. The two result inputs are arbitrary signed 32-bit values. The 64-bit fee and limit inputs are shifted right one bit, covering every nonnegative signed 64-bit amount. The exception for a negative fee is outside this domain.

The following bits in the 32-bit observation word specify the environment. Other bits do not influence the checked outcomes.

| Bit | Observation when set |
|---:|---|
| 0 | The view is open. No destruction of XRP is staged. |
| 2, 3 | The full invariant check returns 147 or −182 respectively. The hard failure takes precedence. With neither bit set the result passes through. |
| 4, 5 | Fail-hard or retry flag, using the actual masks. |
| 6, 7 | The first or second attempt to fit metadata fails. These are independent of the earlier journal-size test. |
| 8, 9 | The protocol-only invariant check or plain reset fails. These observations are shared across repeated calls. |
| 10 | The persistent-change handler reports failure. |
| 11 | The fitting attempt supplies metadata. The indicator is that attempt's number. |
| 12 | Dry run. The caller reports no application. It can return metadata. |

The [persistent-change handler](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1558-L1668) is represented by success with its original result and a capped fee, or a failure with −192. Plain reset similarly returns success or −192. In both cases the adapter clears staged destruction and models the fee as the lesser of the incoming fee and spendable amount on success. It never simulates the removal of specific ledger objects. A separate [reset check](Reset.md) exercises the release logic that computes these effects for multiple payer roles. The [invariant implementation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp) and actual metadata are additional proof obligations.

## Checked properties of the caller

[Six counterexample queries](evidence/operator_apply/results.json) are unsatisfiable for the [contracts](machine/check_operator_apply.py). A one-instruction change to the second size failure code produces a satisfiable counterexample query.

* The preclaim result determines whether the local result is consulted. A journal size strictly above 5,200 overrides the result with 145. Fail-hard excludes a fee claim. When retries are enabled, the ordinary claim path is suppressed except for codes 145, 148, 150 and 169.
* Eligible outcomes pass through the full invariant check. A resulting 147 requests a reset and protocol-only recheck. A hard failure excludes the transaction. There are at most two metadata application attempts.
* If metadata does not fit on the first attempt, the caller tries a plain reset with code 145. If the second attempt is also oversized it reports −181 and excludes the transaction. Both the first staged burn and the retry's staged burn are absent from the reported committed effect.
* Kind 0 denotes no reported application, 1 the original application, 2 persistent changes and 3 a plain reset. The burn projection returns zero unless the outcome is reported applied on a closed ledger. A successful reset retains one capped charge. The adapter defines how discard clears staging. Correctness of the server's actual storage is still required.

The individual contracts allow arbitrary result integers and inconsistent observations so the behavior of the decision block can be checked without assuming valid inputs at every call. This includes branch combinations that production callers may exclude.

## Composing four compiled adapters

[check_commit.py](machine/check_commit.py) builds expressions from the checked instructions of **17 entry points** across the [Payment](Payment.md), [Transactor](Transactor.md), caller and [reset](Reset.md) images. It feeds the fee deduction into the native payment, passes the native result to the caller and compares the reset against the original balance and sequence. It uses no previous solver responses as assumptions. The final selection among the tentative transfer, source-only reset and original state is an explicit part of the harness. Agreement with actual persistence and rollback remains open.

The domain is an admitted ordinary transfer between distinct existing accounts, with a matching non-wrapping sequence, sender-paid fee, no ticket or additional persistent effects and at most 5,200 journal entries. The view is closed, final, without fail-hard or dry run. Both balances are nonnegative and together at most 10¹⁷ drops. Amount lies in 1 through 10¹⁷, the nonnegative fee is covered and below 10¹⁷, and reserve and base are nonnegative with amount plus reserve fitting a signed 64-bit word. Invariant, reset, persistence, metadata size and metadata presence observations remain independent inputs. The reset candidate models a successful ordinary reconstruction. Failure observations can exclude it.

The [ten safety queries](evidence/commit/results.json) cover path completeness, local result classification, the branch and attempt count, exact final code and metadata indicator, reset reconstruction, the amount burned, sequence movement, fee-only balances, retained transfer effects and exclusion. The burn equals the supplied fee on reported application and zero otherwise. The sequence increases exactly once on application. In the source-only case the receiver stays unchanged and the sender loses just the fee. In the full case the native debit and credit are retained. The [separate direct-transfer equations](Payment.md) establish their arithmetic meaning.

Seven additional satisfiable queries exercise a transfer, two types of persistent claim, invariant replacement, metadata replacement, two oversize outcomes in succession, and rejection at the protocol check. None is a live ledger transaction. [Routing](Routing.md) treats the related branch logic in Lean. The identification of the two input representations and their relationship to rippled remain manual.
