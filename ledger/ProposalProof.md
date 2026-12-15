# Transaction proposals and ticket histories

**Cosign is marked unsupported in the [3.5.0 feature registry](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/features.macro#L18).** This study evaluates the code with an explicit Cosign rule. It makes no claim of network activation. With that rule absent, the proposal-specific projection does nothing. Ordinary ticketed transactions outside this projection can still operate without Cosign.

[Admission](ProposalCreate.md) · [Cancellation and ticket checks](ProposalHelpers.md) · [Invariant projection](proofs/ProposalJournal.lean) · [Native comparisons](ProposalNative.md) · [Executable example](proofs/ProposalExample.lean)

## Principal theorem

[`ProposalProof.combined`](proofs/ProposalProof.lean) covers a finite sequence of creation attempts, cancellations, ticket-consuming transactions and account cleanup operations. The sequence can include rejected or discarded attempts. No new tickets enter this model during the sequence.

- Every proposal still present has a live ticket for its proposed transaction's account and ticket number. Its stored transaction has the modeled unsigned shape. The assumption on the starting state is [`ProposalPolicy.Sound`](proofs/ProposalPolicy.lean).
- A ticket cannot occur twice in the list of retained consumptions. Each consumed ticket was initially present. After consumption, the ticket and any associated proposal are absent.
- For an initially reserved ticket, until a cancellation or account sweep is retained, the proposal either remains unchanged or is removed by a matching transaction that consumes its ticket. Rejections do not break this guarantee. [`normalized`](proofs/ProposalProof.lean) strengthens the match to equality of normalized signing bytes under the shared decoder and framing assumptions. The same statement applies to a suffix starting just after creation.
- For any duplicate-free list of slots covering all actions, the final proposal reserve total equals the initial total plus the signed changes in the execution journal. This holds for any selector on a row. For each account, the changes assigned to its reserve equal the units it owns, minus units sponsored for it, plus units it sponsors for others, measured as changes over the sequence. Ticket reserve units are separate.

## A checked example

[The payment fixture](proofs/ProposalPayment.lean) proposes 1,000,000 drops from account 42 to account 84, with a fee field of 20 and ticket 9. The ledger snapshot includes only the target account. The outer transaction uses a synthetic validity verdict. The example concerns the reservation. It does not transfer XRP.

| Attempt | Result in [the checked history](proofs/ProposalExample.lean) |
|---|---|
| Create | Reserves ticket 9 and requests five owner units. |
| Repeat the creation | Duplicate result 149. The existing proposal stays in place. |
| Unrelated account 87 cancels at time 1009 | The proposal is live. Cancellation fails. |
| Change the amount to 1,000,001 drops | The payment no longer matches. The reserved ticket cannot be used for it. |
| Match the proposed amount, but fail the directory removal | The enclosing view retains no change to the modeled objects. |
| Consume with the matching payment, then repeat | Exactly one consumption. The ticket and proposal disappear. Net proposal reserve change is zero. |

An alternate continuation chooses cancellation by account 87 at time **1010**, exactly the expiration. The reservation ends and the ticket remains. The changed payment then passes the ticket check. Expiration expands who may cancel. [The reservation check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L812-L831) itself tests the payload while the row exists.

## Connection to the release

- [`ProposalBook`](proofs/ProposalBook.lean) overlays the current ticket and row maps on the ledger observations at every creation. [The admission model](ProposalCreate.md) checks the outer and proposed transactions, parties, delegation, expiration, ticket existence and vacancy. [Application](proofs/ProposalApply.lean) models the [account, reserve, page and sponsor decisions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/proposal/TransactionProposalCreate.cpp#L298-L340). [`authorized`](proofs/ProposalPolicy.lean) rules out reusing the outer ticket for the inner transaction. It proves that a new proposal is still live at the next ledger number if the close time is held fixed.
- The [cancellation rule](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/proposal/TransactionProposalCancel.cpp#L34-L99) permits the owner, target or named delegate while live. [`ProposalTrace.paired`](proofs/ProposalTrace.lean) joins this rule to reservation lifetime. [`ProposalPolicy.ticket_check`](proofs/ProposalPolicy.lean) links the ordinary ticket condition to the independent common sequence checker when its ticket lookup agrees. Cleanup calls the [deletion helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/ProposalHelpers.cpp#L103-L146), including on the modeled [sweep path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L947-L962).
- [`ProposalBalance`](proofs/ProposalBalance.lean) uses the actual modeled application deltas. A [Batch costs ten units and other proposals cost five](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/ProposalHelpers.h#L26-L39). [`ProposalJournal`](proofs/ProposalJournal.lean) separately checks projected edits against [ValidTransactionProposal](InvariantSponsor.md). The [20,509-case comparison](ProposalNative.md) covers extracted C++ methods with adapters.

## Boundaries

The model works on typed account and ticket pairs. The ID used to cancel a proposal is supplied for that slot and must resolve to the same object. Hashing, ID resolution, stable reads, signer lists, common validity, directory and reserve results, parent disposition, ticket cleanup success and account-sweep authority are inputs. Creation uses an explicit outer request and checks that it is not a dry run. Cancellation and consumption assume the appropriate common gates. Other effects of the outer transaction, including consumption of an independent outer ticket, must be modeled separately.

A retained consumption can represent either successful execution or fee-only application. The history does not decide which occurred or verify balance changes. The journal records required proposal units, without establishing that physical account counters were correctly changed or that all reserve obligations can be funded. The payment fields are synthetic. The model does not establish signature validity, finality, deployment, or full correspondence to the validator implementation.
