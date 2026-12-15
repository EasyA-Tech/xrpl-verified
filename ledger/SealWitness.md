# Three child ledgers from one test payment

**These are caller tests with externally chosen size outcomes.** The [measured transfer](Measured.md) instead serializes the two account changes. Its 291 bytes fit. The [restricted size theorem](Footprint.md) excludes either oversize branch for the required-fields-only profile.

[SealWitness.lean](proofs/SealWitness.lean) proves that [Closure.run](proofs/Closure.lean) and [Seal.construct](proofs/Seal.lean) admit concrete examples of payment, fee-only replacement and exclusion. All three start from the same synthetic parent, policy and [171-byte fixture](PipelineWitness.md). Only the two observations about oversized metadata vary.

| Metadata observations | Decision | Sender balance | Sender sequence | Receiver balance | Child supply |
| --- | --- | ---: | ---: | ---: | ---: |
| First attempt fits | [Payment](proofs/SealWitness.lean#L87), code 0 | 2,999,988 | 2 | 3,000,000 | 5,999,988 |
| First oversized, second fits | [Fee only](proofs/SealWitness.lean#L107), code 145 | 3,999,988 | 2 | 2,000,000 | 5,999,988 |
| Both oversized | [Excluded](proofs/SealWitness.lean#L122), code −181 | 4,000,000 | 1 | 2,000,000 | 6,000,000 |

All balances and supply values are in drops. The parent has sequence 100, a supply of 6,000,000 drops and a state root computed from the initial tree. The child has sequence 101, close time 1010 and resolution 10, with agreement set to true. The [construction](proofs/SealWitness.lean#L57-L85) supplies no maintenance edits. Each alternative contains at most one receipt, so distinct transaction IDs require no collision assumption.

[three_routes](proofs/SealWitness.lean#L24) derives the decisions from the byte dispatcher. In the successful case the model verifies generated paths for both updated accounts and the transaction payload against the child header's two roots. In the fee-only case the sender pays 12 drops, the receiver stays unchanged and the state tree differs from the payment tree. Exclusion preserves the original state and produces an empty transaction tree.

The metadata observations are external inputs to [Routing](Routing.md). The one-byte [metadata](proofs/SealWitness.lean#L63) values 0 and 145 are synthetic tags for committed receipts. The witness does not calculate an overflow from these tags. The signature oracle recognizes only the dummy fixture, and the account encoding is a mathematical test encoding. The construction works for every model hash function and proves path completeness without establishing hash security, actual ledger acceptance, production maintenance or consensus finality.
