# The 33 protocol checks on a retained transaction

[Summary](README.md) · [Slot-by-slot source map](InvariantCoverage.md) · [All theorem statements](evidence/statements.txt) · [Rebuild](Implementation.md)

**The Lean model computes all 33 protocol checks without accepting any of their verdicts as inputs.** It operates on a transaction type, rules, an ordered journal of changes, fee information and typed observations of fields and helper results. It covers the original attempt, an invariant retry and a metadata retry. This is one stage in the application of a transaction. It leaves open whether the linked validator always produces those observations and faithfully implements the mathematical functions.

[The restricted payment composition](PayDispatch.md) derives the journal, account fields, size tests and decision from the packet and stored accounts. Its [signed exercises](PayFixture.md) are separate from the synthetic protocol matrices.

## The main result

[ProtocolIff.preserved](proofs/ProtocolIff.lean) is a two-way statement for any one modeled pass. Assume a normal return, fewer than 2³² modified entries, the standard transaction hook and an incoming result of zero or at least 100.

> The pass leaves the incoming result code unchanged if and only if the stated conditions for all 33 protocol checks hold on that pass.

This includes a consequence in each direction. A successful pass certifies all conditions. If all conditions hold, the modeled pass cannot introduce an invariant failure. A failing condition gives the [dispatch failure code](proofs/InvariantDispatch.lean), 147 on a first failure and −182 on a failed 147 retry. The caller can still change or discard an attempt in response to metadata, reset or dry-run decisions.

The [release tuple](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/invariants/InvariantCheck.h#L456-L503) fixes the 33 names and their order. The [source scan](tools/invariant_table.py) checks that the additional transaction hook has an empty visitor and an affirmative finalizer in the 84 classes used by the 86 registered types on this pin. Generic [exception and callback dispatch](InvariantDispatch.md) remains separate. The normal-return theorem assumes setup, reads, visits and finalizers complete, even on a failed Boolean decision.

| Layer | Slots | Contribution |
|---|---|---|
| [Initial six](InvariantAccounting.md) | 1–6 | Authorized fee, account removals and cleanup, types, XRP balance bounds and net XRP |
| [Eight more](GuardView.md) | 7–12, 22, 30 | Trust lines, freeze policy, offers, escrow, account creation and pseudo-accounts |
| [Fourteen more](JournalChecks.md) | 13–15, 17–19, 21, 24, 27–29, 31–33 | NFT, clawback, permissioning, fields, loans, token balances and transfers, proposals and sponsorship |
| [Issuance and confidential tokens](JointMPT.md) | 16, 26 | Issuance and holder transitions, field shape, versions and confidential accounting |
| [AMM](InvariantAMM.md) | 20 | Pool observations, LP supply conditions, deletion and transaction-specific tests |
| [Loan broker](InvariantBroker.md) | 23 | Deletion, sequence, debt, cover, asset conditions and related ledger reads |
| [Vault](VaultInvariant.md) | 25 | Share issuance, cash balances, paired movements, fees, dates and transaction-specific tests |

The [index generator](tools/invariant_coverage.py) independently compares the disjoint branch sets with the release tuple. It checks the cases of the converse proof as well. The six base conditions include the word-level fee, net and balance predicates. Further bounds are needed to interpret them as exact arithmetic.

## From a pass to a committed state

1. [ProtocolInputs](proofs/ProtocolInputs.lean) projects all five final checks from the same key-ordered walk as the earlier 28. The projected lists have matching keys and no duplicate keys. Vault and broker field trees coincide with the immutable-field images. AMM and token flags use those trees. Token balances and vault token rows share public amounts. Loan and broker reads use one broker and vault lookup pair. The transfer rule reuses the token lookup. Independent observations still require a consistent interpretation.
2. [ProtocolExact.total and independent](proofs/ProtocolExact.lean) prove, for any protocol slot, that the output is present and that replacing every field of the old callback record cannot change that answer. The full function including the extra transaction slot is unchanged exactly when the transaction-specific finalizer agrees. `walk` derives the finalizer order and the exact list of row indices seen by every protocol check.
3. [ProtocolExecution.Request](proofs/ProtocolExecution.lean) has no input field for a verdict. Its three journals contain commands, a tentative state table and lookup observations. The [route](proofs/GuardRoute.lean) chooses the journal using the actual dispatch result and metadata observations. A retry uses its own journal. `replay` proves that the selected pass succeeds again in both callback scopes.
4. [ProtocolExecution.successful](proofs/ProtocolExecution.lean) produces a certificate for an applied result. It includes every protocol vote, the conditions for all four layers, the accounting acceptance test, the payer and fee relation, the equality between the selected journal burn and the charged fee, and the XRP equation on the support plus any extra keys. [ProtocolView.fee_exact](proofs/ProtocolView.lean) shows why using the authorized fee in the vault model is sound on an included result. Success charges the authorization, and the vault branch skips other result codes.
5. [ProtocolHistory.reconciliation](proofs/ProtocolHistory.lean) lifts this through finite sequences of applied and skipped steps. Applied steps carry the per-attempt certificate. The history preserves the stated account, escrow and amount-tree conditions from a sound starting state. Keys outside the union of touched keys agree at both ends. For the ordered, deduplicated support with any extra keys, the following equations hold.

~~~text
ending XRP held + sum of charged fees = starting XRP held
0 ≤ sum of charged fees ≤ sum of included fee authorizations
~~~

The one-step result uses [GuardBounds.Inputs](proofs/GuardBounds.lean). In particular the selected commands must execute to the supplied table with zero initial burn, the payer policy and budget must be admissible, cleanup conditions must hold and the channel and sponsorship observations must satisfy the specified bounds. The history additionally uses amount enforcement and the width conditions for substituting the generated guard expressions. The name `compiled` in these modules refers to selected generated formulas within the Lean model. [The machine report](Implementation.md#risc-v-results) states exactly which branches have binary evidence.

## Additional consequences

- [ProtocolSupply.full](proofs/ProtocolSupply.lean) preserves a numeric difference for every issuance, taking outstanding supply less public, locked and confidential amounts. It uses an accurate untouched state, well-formed images, enough numerical range, erasure conditions and the branch-specific accounting premises. The confidential field is an observed numeric amount. Cryptographic correctness is a separate obligation.
- [ProtocolVault](proofs/ProtocolVault.lean) proves the selected deposit, withdrawal, deletion and field-identity consequences. The exact XRP results require the indicated amendment and arithmetic premises.
- [BrokerJoint](proofs/BrokerJoint.lean) relates the selected broker and loan observations, including the conditions on retained loans when a referenced broker disappears. It lifts broker constraints across related edits with matching observations.

## Replaying the examples

[The optional fixture](protocol-test/ProtocolFixture.lean) evaluates the ordinary and formula-substituted routes. It uses a synthetic account insertion with a starting sender balance of 100 drops, a 20-drop credit and a two-drop fee. On transaction type 0 the receiver’s expected sequence is 1000. These examples illustrate which state is retained.

| Input change | Outcome | Sender | Receiver | Burn |
|---|---|---:|---:|---:|
| Sequence 1000 | Success, 0 | 78 | 20 | 2 |
| Sequence 1001 | Invariant fee claim, 147 | 98 | Absent | 2 |
| First metadata too large | Metadata fee claim, 145 | 98 | Absent | 2 |
| Both metadata attempts too large | Excluded, −181 | 100 | Absent | 0 |
| Dry run with sequence 1000 | Preview, 0 | 100 | Absent | 0 |

The [688 rows](evidence/protocol.log) reuse this journal across 86 transaction codes, two sequence values and four metadata or dry-run settings. The first five columns are type, sequence, first metadata flag, second flag and dry-run flag. Brackets list failing first-pass checks. A missing account is written as −1. The test compares the outcomes shown and the two selected account observations on application. A transaction type paired with this artificial journal need not represent a valid transaction of that type. The test supplies no evidence of reachability through preflight or of correct execution by every transaction processor.

Run from the extracted package directory with Lean 4.19.0 on the path. The [script](protocol-test/check_protocol.py) builds the required Lean modules in a temporary directory, checks the transcript digest and independently checks fee and rollback outcomes. This finite exercise is outside the theorem count.

~~~sh
python3 -B protocol-test/check_protocol.py
~~~

## Remaining proof boundary

No percentage of whole-ledger verification follows from this tuple being complete. Full verification still requires a correspondence proof from the actual executable to the models, correct transaction writes and metadata derivation for every reachable path, faithful arithmetic and cryptographic primitives, storage and recovery, and distributed consensus safety and progress under explicit network and validator assumptions. See the [inventory](Coverage.md) for the per-type obligations.
