# A successful modeled Payment and two rejections

[PipelineWitness.lean](proofs/PipelineWitness.lean) proves that the Payment model has a successful execution with a change of state. [The main theorem](proofs/PipelineWitness.lean#L195) has no unproved input hypotheses. It constructs canonical initial and final states, proves that [Pipeline.step](proofs/Pipeline.lean#L88) accepts the 171-byte [fixture](proofs/PaymentPacket.lean#L264-L274), and proves two rejections.

**The signature check is a test double.** It compares the supplied public key, signature and signing bytes with the three fixture values. The fixture contains dummy key and signature bytes. No claim is made that these bytes would pass a cryptographic check or that rippled would accept this transaction.

## State changes

The fixture sends 1,000,000 drops and charges the sender 12 drops. The model uses two existing accounts. These are synthetic balances and policy settings.

| Projection | Before | After |
| --- | ---: | ---: |
| Sender balance in drops | 4,000,000 | 2,999,988 |
| Sender sequence | 1 | 2 |
| Receiver balance in drops | 2,000,000 | 3,000,000 |
| Receiver sequence | 3 | 3 |
| Receiver password-spent flag | true | false |
| Supply in drops | 6,000,000 | 5,999,988 |

[successful_step](proofs/PipelineWitness.lean#L97) proves the actual result of the model's step function. [after_step](proofs/PipelineWitness.lean#L106) proves the account reads, unchanged lookups at all other keys, final supply and exact tree restoration by reversing the two writes. Restoration refers only to the tree. [accounted](proofs/PipelineWitness.lean#L117) connects the result to the [accounting model](Accounting.md) using an empty frame. [changed](proofs/PipelineWitness.lean#L124) proves that the trees differ. [proof_paths](proofs/PipelineWitness.lean#L133) proves that both paths generated from the final tree recover the corresponding stored records for any model hash. This does not imply collision resistance or distinct root hashes.

## Why the checks pass

- The [test keys](proofs/PipelineWitness.lean#L29-L36) are 32-byte big-endian representations of 1 and 2. Their last bytes differ. This bypasses production ledger-key derivation.
- The [initial tree](proofs/PipelineWitness.lean#L68-L80) is obtained from [existing_pair](proofs/AccountJournal.lean#L287). Account payloads use the injective [counting code](proofs/AccountJournal.lean#L266-L285). [recover_iff](proofs/PipelineWitness.lean#L15) and [codec](proofs/PipelineWitness.lean#L60) establish its partial inverse. The witness uses classical choice for the inverse and states. It is a mathematical existence proof with no production AccountRoot serialization.
- The [policy](proofs/PipelineWitness.lean#L38-L58) maps the fixture key to sender 1 with an enabled master key and no regular key. Reserve and base are each 1,000,000 drops. No destination tag is required, and the destination is unrestricted and has no pseudo-account flag. [checks](proofs/PipelineWitness.lean#L82) discharges every [gate condition](proofs/Pipeline.lean#L78-L86).
- [only_fixture](proofs/PipelineWitness.lean#L142) and [initial_result](proofs/PipelineWitness.lean#L154) characterize the narrow acceptance policy. The [signing-byte theorem](proofs/PaymentPacket.lean#L184) fixes the fields other than the signature. The oracle fixes the signature too. Consequently the only successful input in the initial state is the exact fixture byte list.

## Rejections

1. [Immediate replay](proofs/PipelineWitness.lean#L167) fails. The sender still meets the funds check, but the fixture carries sequence 1 and the stored sequence has advanced to 2.
2. [Verification failure](proofs/PipelineWitness.lean#L186) results in rejection for every state and input under a policy that changes only the verifier to return false. This includes the original fixture and original state.

The witness addresses satisfiability of the composed model. The comparisons to release code and the remaining assumptions are in [PaymentPacket](PaymentPacket.md), [AccountJournal](AccountJournal.md), [SHAMap](SHAMap.md) and [Accounting](Accounting.md).
