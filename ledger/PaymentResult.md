# From a signed XRP payment to a child ledger

[Report](README.md) · [Lean result](proofs/PaymentResult.lean) · [Inputs and implementation](proofs/HistoryPayment.lean) · [Executable examples](SkipFixture.md)

[The extended builder](PayDispatch.md) checks both the transfer and fee-only outcomes. The success-only theorem here remains the basis of the earlier comparator.

**The result applies to a single successful, direct, sender-funded XRP Payment between two existing accounts.** The input is a byte list, a parent header, an account-state tree, configuration and timing. The builder reads the records it needs and returns a child block with metadata, or returns no result. It takes no receipt, amount, fee charge, outcome code, account balance, prior hash list or write set as an extra argument. Those values come from the packet, stored data and modeled success branch.

[The validated selector](Validation.md) strengthens this result with common preflight and preclaim checks, signature encoding, derived network and key conditions and eleven adapter contract terms. The builder discussed here remains its comparison point.

## What the theorems say

[`HistoryPayment.build_iff`](proofs/HistoryPayment.lean) characterizes the builder's exact output given a canonical initial tree and separation of the LedgerHashes and account keys. The output exists with the given marks and block exactly when the prior rows pass the stated history conditions, the packet and accounts meet the admission predicate, and the modeled execution closes with those marks and that block. The proofs [construct the successful execution](proofs/StoredPayment.lean) from admission and the parent facts. They recover the same output from a closing execution. [`PaymentResult.summary`](proofs/PaymentResult.lean) then gives the following consequences of every successful return.

| Observation | Consequence |
|---|---|
| Packet | The restricted parser accepts precisely the input bytes for this packet. The [local predicate](Decoded.md) and [selected feature and flag checks](Activation.md) pass. |
| Sender | The SHAMap lookup returns the encoding of the old sender row with balance reduced by amount and fee, sequence incremented by one and the new previous-transaction fields. |
| Destination | The lookup returns the encoding of the old destination row with amount added, the password-spent bit cleared and the new previous-transaction fields. |
| Supply and linkage | The child references the parent digest and increments its sequence. Adding the packet fee to the child's total drops restores the parent's total. |
| Metadata | There is one mark. Its result is zero and the transaction index is zero. The body consists of the two generated account changes in key order. The serialized metadata occupies at most 291 bytes. |
| Transaction root | Verification of the generated transaction proof against the header's transaction root returns the exact framed packet and metadata. |

`PaymentResult.exact_writes` proves the two lookup equalities by following the actual modeled commit. Separate LedgerHashes writes leave those account payloads unchanged. The proof handles arbitrary old balances, account IDs and packet values meeting its conditions. It uses [the stored fields](RootEffects.md), including the previous transaction references. It does not infer those fields from the three-value account projection.

## What the program reads

1. [HistoryPayment.load](proofs/HistoryPayment.lean) looks up the rolling LedgerHashes entry and, every 256th parent, a historical page. The [decoder](SkipCodec.md) rejects malformed present values. The parent height must be positive. A recent row must end one before the parent height, with exactly the smaller of 256 and the number of preceding positive heights. On a page update, a present page must end 256 before the parent and fit the page slot. Distinct recent and historical keys are checked when both are used. These are explicit restrictions of this builder.
2. [LedgerPayment.prepare](proofs/LedgerPayment.lean) computes the parent state digest and compares it to the supplied header. It obtains a reserve schedule from a supported [FeeSettings](FeeSettings.md) record or inherited settings. It reads the XRPFees and SmartEscrow flags from the rule snapshot. It also requires the account-specific preauthorization key to be absent or contain a matching [DepositPreauth](DepositEntry.md) record. That extra check applies even when the destination would allow a deposit without looking up the record.
3. [StoredPayment.check](proofs/StoredPayment.lean) decodes [the eight-field packet](PaymentPacket.md) and the [required-field AccountRoots](RootCodec.md). It checks account names, balances against supply, sequence bounds, compatible prior references, the supplied verification and signer functions, and the [stored policy](StoredPolicy.md). The old sender balance must cover the amount plus the larger of the requested fee and reserve. Only the ordinary master-key path is included.
4. [The closing functions](SkipClose.md) update both accounts and the history records, generate metadata, construct both trees and compute the header. [SHA-512Half](SHAHalf.md) and the release account-key preimage supply the concrete digest functions. The proof builds a two-account projection internally. The stored tree can contain other data.

## Reading a failure or a successful test

A missing result means this restricted successful path did not apply. It gives no validator error code. A real attempt could be excluded, retried or charged a fee. The more general [ordered replay](RootReplay.md) has separate conditional results on mixed outcomes. It takes additional decision inputs.

The [three examples](SkipFixture.md) start from independent synthetic ledgers. They pass the exact fixture key, signature and message to a fixed equality predicate in Lean. Node checks the corresponding cryptography separately. The examples include artificial history and known test identities. No live transaction was created or submitted.

The application theorem assumes a canonical stored tree and that each used LedgerHashes key differs from every account key in the model. It checks the parent state commitment. It assumes a genuine parent, correct past hashes, valid starting ledger and consistency of the configured verifier, signer, inherited settings, rules and close time with the intended execution. The [historical retrieval result](proofs/SkipClose.lean) needs alignment with an actual chain. Field lengths and previous sequence numbers cannot authenticate such a chain.

For a release interpretation, assume the addressed keys are nonzero as required by [Ledger::read](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L475-L493), key namespaces are well formed, input amounts and arithmetic fit release representations and the release uses the modeled branches. This model takes the normal, successful invariant and persistence path. It omits optional fields, other transactions in the same block and system writes beyond LedgerHashes. No claim is made that the complete release parser, cryptographic libraries, preflight, preclaim, state invariants, durable commit or distributed validation have been proved equivalent to this program.
