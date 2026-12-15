# Closed-ledger fee-only replacement

[FeeOnly.lean](proofs/FeeOnly.lean) models a plain reset when a transaction can claim a fee but its tentative effects must be discarded. The sender also pays the fee. The model covers [canonical eight-field XRP Payments](PaymentPacket.md) using a sequence number. No ticket, separate payer, sponsorship or preserved deletion is involved.

**The result is conditional.** The caller must establish that the release selected a resettable outcome in a closed ledger, that authorization and the surrounding transaction checks are satisfied, and that the replacement passes the remaining protocol invariants and fits in metadata. The model does not decide which result code the release chooses.

## Proved effects

Let `B` be the sender's original balance, `F` the packet fee and `f = min(B, F)`. The original view is the transaction's starting state after earlier committed transactions in this ledger. Its balance can differ from an earlier static preclaim view.

| Quantity | Fee-only result | Lean proof |
| --- | --- | --- |
| Sender | Balance becomes `B − f`, sequence advances exactly once, password-spent flag is preserved | [source_only](proofs/FeeOnly.lean#L134), [sequence](proofs/FeeOnly.lean#L149), [limits](proofs/FeeOnly.lean#L157) |
| Other keys | Every other lookup equals its value in the original view. This includes an absent destination if the keys differ. | [source_only](proofs/FeeOnly.lean#L134) |
| State tree | The tree stays canonical and changes even if the fee is zero, since the sequence changes | [changed](proofs/FeeOnly.lean#L289) |
| Closed-ledger supply | The header drops by exactly `f`. Both the resulting supply and sender balance are nonnegative. | [limits](proofs/FeeOnly.lean#L157), [accounting](proofs/FeeOnly.lean#L178) |
| Shortfall | When `0 < B < F`, the sender pays `B` and the balance becomes zero | [shortfall](proofs/FeeOnly.lean#L171) |
| Rebuilding after discard | Using either the original fee or its capped value against the same starting state yields the identical complete result. The tentative tree and tentative fee burn are ignored. | [discard_independent](proofs/FeeOnly.lean#L73), [no_double_charge](proofs/FeeOnly.lean#L124) |
| Resubmission after commit | With the resulting state as a new starting state, the same packet fails the sequence check | [stale_after_claim](proofs/FeeOnly.lean#L190) |

[replace_payment](proofs/FeeOnly.lean#L237) compares the fee-only state to a hypothetical successful [Pipeline](proofs/Pipeline.lean) transfer from the same original state. In this case the full fee is affordable. Both outcomes deduct the same fee from supply. The reset leaves the destination unchanged and the sender retains the amount that would have been transferred. The two resulting trees differ. This comparison supplies a way to instantiate the fee-only premises from [the payment witness](PipelineWitness.md) without assuming any actual metadata overflow.

## Preconditions and accounting

[reset_iff](proofs/FeeOnly.lean#L89) characterizes successful returns and [can_reset](proofs/FeeOnly.lean#L110) proves existence under the model's local conditions. These include a known source, canonical payment bytes, success of the policy's signature oracle and single-key check, a matching sequence whose increment fits 32 bits, and `0 ≤ B ≤ original supply ≤ 10¹⁷`. A positive specified fee requires a positive original balance. The amount actually charged must be below 10¹⁷ drops. Tree and typed-record guarantees require a canonical initial tree and an account encoder and partial inverse satisfying [CodecOK](proofs/Pipeline.lean#L29). Ledger keys, account serialization and cryptography remain abstract.

The [charge](proofs/FeeOnly.lean#L23) uses [Accounting.resetFee](proofs/Accounting.lean#L302) for an ordinary payer. [retry_candidate](proofs/FeeOnly.lean#L207) identifies the matching accounting candidate for any unchanged frame of other entries. [oversize_resolution](proofs/FeeOnly.lean#L268) assumes an oversized first selection with either the original fee or its capped value. In the accounting model, the replacement survives exactly when both external checks and metadata fit succeed. Otherwise resolution returns no candidate. The frame proof does not enumerate a real ledger's entries.

## Mapping to XRPLF/rippled 3.5.0

- [Sequence check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L759-L796), [sequence consumption](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L865-L875) and [ordinary payer selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1537-L1547) identify the account and update.
- [Fee availability](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L658-L679) distinguishes a positive shortfall in a closed ledger from retry or rejection. [Transactor::reset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1399-L1482) discards tentative state, rereads the account, caps the fee, debits it and consumes the sequence.
- [TransactionFeeCheck](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L99-L131) checks the actual charge against zero, the supply cap and the signed fee. [resetToFeeClaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1485-L1500) runs the protocol invariants again.
- [Invariant failure, fee destruction and oversized metadata](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1827) show the two reset contexts and the second size failure that excludes the transaction. [Cases preserving selected deletions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1588-L1634) lie outside the one-write guarantee.

This is a hand-written transition model. It leaves C++ refinement, other result paths, open ledgers, dry runs, tickets, sponsored or delegated fees, invariant selection and actual metadata sizing open.
