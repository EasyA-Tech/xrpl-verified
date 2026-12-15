# What the selected journal proves

[Summary](README.md) · [All 33 protocol checks](InvariantCoverage.md) · [Lean statements](evidence/statements.txt)

**This intermediate model computes 28 of 33 protocol finalizers.** Every computed verdict comes from the attempt's own result code, observations and ordered ledger changes. A failed tentative attempt can lead to a different fee-only journal. For an included result the proofs follow the journal that survived the retry and metadata decisions.

[ProtocolView](ProtocolView.md) computes the five answers left as inputs to this layer. They are `ValidMPTIssuance`, `ValidAMM`, `ValidLoanBroker`, `ValidVault` and `ValidConfidentialMPToken`. The transaction-specific callback sits outside this tuple. [JournalLinks.footprint](proofs/JournalLinks.lean) characterizes exactly which original finalizer answers matter to the full function from check names to results. Replacing any of the other 28 answers leaves that function unchanged. This statement concerns finalization. The dispatcher's setup, reads, visits and possible exceptions still have their own inputs.

## How to read the evidence

| Protocol slots | What is computed | Detail |
|---|---|---|
| 1–6 | Fee, root deletion, cleanup, ledger types, balance limits and XRP supply | [Accounting](InvariantAccounting.md) |
| 7–12, 22, 30 | Trust lines, freeze policy, offers, escrow, account creation and pseudo-accounts | [First fourteen checks](GuardView.md) |
| 13–14 | NFT page content, local links and issuer counters | [NFTs](NFTInvariant.md) |
| 15 | Clawback counts, selected balances, amount and identity tests | [Clawback](Clawback.md) |
| 17–19 | Permissioned domains, permissioned trading and book directories | [Domain rules](InvariantDomain.md) |
| 21, 28 | Immutable fields, sticky loan flags and recursive amount validity | [Field and amount checks](FieldPolicy.md) |
| 24 | Loan state, payment progress and maturity rules | [Loans](LoanInvariant.md) |
| 27, 29 | Public MPT balance changes, transfers and authorization | [Balance](MPTBalance.md) · [Transfer](MPTTransfer.md) |
| 31–33 | Transaction proposals and both sponsorship reconciliations | [Proposals and sponsorship](InvariantSponsor.md) |

The [source index](InvariantCoverage.md) checks the order against the release tuple and links to every C++ method. This count measures verdicts computed on typed observations. It gives no percentage of validator code verified.

## From one callback to a committed result

[JournalChecks](proofs/JournalChecks.lean) installs the additional verdicts under the first fourteen. It derives every row from `StateTable.events`, including its full key, edit and lookup facts. `aligned` and `count` prove the edit ordering and length agree with the original callback list. `ordered` proves that a key cannot occur twice on that list. The 32-bit size bound discharges the proposal and clawback count premises.

The same decoded tree supplies the amount and immutable-field checks and both loan images. The same NFT records supply the page and counter checks. Domain, offer and directory tests share the terminal DomainID. Three token checks use one pair of public-token records. Transfer and trust-line checks share the loan lookup context. Proposal, token and clawback keys share one hash function.

`equivalent` proves each new verdict is true exactly when its declarative condition holds. `accepted` derives the conjunction from either dispatch scope. `committed` adds the earlier account, escrow and freeze properties, fee pricing, single burn and XRP accounting equation. `substitute` proves that the generated expressions for seven checks can be substituted together on all attempts, including the discarded ones, under the [width premises](GuardView.md#six-compiled-contracts-for-five-checks). These are Lean proofs about the expected expressions. The [separate machine checks](Implementation.md) relate those expressions to the bounded adapters.

## Three consequences worth checking

**A loan's default flag can change only once during a retained sequence of modifications.** [JournalLinks.loan](proofs/JournalLinks.lean) identifies an actual selected row with an edit in [LoanHistory](proofs/LoanHistory.lean). The prior field observation must agree with the state being tracked. With LendingProtocol and V1_1 active, `default_change` requires transaction type 82, LoanManage, and a change from clear to set. Deleting a key and subsequently recreating it starts a new history.

**XRP and public-token accounting can be proved together.** [JournalSupply.joint](proofs/JournalSupply.lean) combines fee pricing and the XRP commitment with preservation of outstanding supply minus holder balances for each issuance under the public balance rule. If the initial difference is zero, it stays zero. For an unsuccessful result the rule also preserves each of those two totals. The proof requires a valid initial projection, correct issuance keys, properly emptied deletion images and a separate contribution from untouched records. The proof does not derive those observations from arbitrary stored bytes.

**A valid initial ledger projection stays valid over a finite history.** [EntryHistory.reconciliation](proofs/EntryHistory.lean) covers applied attempts and skipped steps. It proves native balance bounds, recursive amount validity of live entries, equality of unmentioned keys, nonnegative total fees bounded by total authorizations, and the equation below over the deduplicated union of touched keys and any additional finite list.

~~~text
final XRP held + total burned fees = initial XRP held
~~~

The image update looks at the actual visit even if the XRP projection of the entry is unchanged. The history requires the relevant cleanup rules, the stated accounting and width inputs and a valid starting state. It makes no assumption that a rejected attempt's edits should persist.

## What still separates this from the whole ledger

The input tables, metadata size choices, rule snapshots, field decoders and helper lookups must correspond to the real execution. Different projections can still disagree where they are independently supplied. Signed intermediate arithmetic, callbacks that can throw, and source-to-model correspondence have the local qualifications in each chapter. Full validator correspondence for the checks, complete transaction processors, storage, networking, cryptography and end-to-end consensus remain open. See the [complete type inventory](Coverage.md).
