# Direct payments in an account-state tree

[AccountJournal.lean](proofs/AccountJournal.lean) builds on the [SHAMap mutation proofs](Mutation.md). Its 18 named theorems connect two projected account records to key lookups, membership proofs and the resulting state root. The model assumes two distinct, existing keys in a canonical tree.

**The two replacements always commit in the model, leave all other lookups unchanged and can be reversed to recover the exact original tree and root.** These conclusions hold for arbitrary new account data. The theorem concerns storage of already chosen changes. Payment admission is a separate obligation.

## What each result requires

| Result | Conditions and conclusion |
| --- | --- |
| `payment_commit`, `reversed_updates` | Given the old encoded records, replacing source and destination succeeds in either order. The final tree is canonical, both new byte strings are present and every other lookup is unchanged. No hash or encoder injectivity assumption is needed. |
| `payment_restore`, `restored_root` | Replacing both new records with their original bytes restores the tree structurally. Consequently the digest is restored for any hash. This operation is an inverse in the model. It does not reverse a transaction on the network. |
| `payment_records` | A caller supplies an encoder from a key and a projected account to bytes. Under `Binding`, two accounts at the same key that encode to identical bytes have identical fields. That permits exact recovery of the new records by a mathematical inverse. Encoding the same bytes at two distinct keys is allowed. |
| `payment_proofs`, `conflicting_proof` | The new tree's own decoded membership paths verify to the two new byte strings. Under encoder binding, accepting a different projected record at that root requires a hash collision or a nonempty node hashing to zero along the relevant paths. |
| `payment_root_iff`, `payment_root_exception` | Under binding and no collisions between corresponding source and destination walks across the two states, the roots agree exactly when both records are unchanged. Without the no-collision premise, the second theorem exhibits a hash exception on a changed key's paths if roots agree. |

## The projected account

The three fields are an integer balance in drops, a natural sequence number and the [password-fee flag](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L134-L141). For a successful sequence-based payment with a source-paid fee, the special case follows [sequence consumption](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L865-L879), [fee payment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L989-L1008) and the [direct native transfer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L868-L876).

* The source loses the amount and fee, advances its sequence once and retains its flag.
* The destination gains the amount, retains its sequence and clears the flag.

`transfer_fields` proves the balance, fee and field equations with explicit funds, supply, fee and sequence bounds. `transfer_commit` proves the storage effect for these choices of replacement data. Its positive-amount hypothesis makes the destination different, which alone forces a root change under the corresponding path's no-collision premise. That theorem does not check funds or authorize a payment.

`witness_binding` proves the encoder hypothesis is satisfiable using an artificial counting code. `nonvacuous` uses it for a modeled four-drop transfer and one-drop fee, reducing the sender from ten to five drops and increasing the destination from two to six. These synthetic values exercise the mathematics only.

## Correspondence limits

[Ledger::rawReplace](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L585-L594) serializes a full record before replacing it. The [AccountRoot schema](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L129-L161) contains additional fields, including previous transaction information that [threading](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L604-L636) can change. A fixed encoder of these three fields cannot by itself account for every such change. No theorem equates the modeled root with a production state root. Concrete key derivation, full serialization, additional writes, ticket deletion, condition checks, transaction metadata, database effects and SHA-512Half implementation remain outside this proof.
