# Amendment voting and activation

[Amendments.lean](proofs/Amendments.lean) models one known amendment, starting disabled with no recorded majority. It separates the local voting policy from the ledger operation that applies an agreed amendment transaction. The history theorems assume the ledger includes and applies each modeled proposal exactly as issued, with no other actions affecting that amendment.

## What Lean proves

- **Vote counting.** [`refreshed_majority_iff`](proofs/Amendments.lean#L336) proves that the refreshed tally passes exactly when five times the yes count exceeds four times the number of available records. With 35 available votes, 28 fails and 29 passes. One yes out of one passes. Zero available votes fails.
- **Cached votes.** A new validation replaces the previous position, including when the new position is no. In the absence of a new validation, [`refresh_missing`](proofs/Amendments.lean#L28) retains the record through its expiry second and removes it afterward. A present no counts in the denominator. An expired record does not.
- **Continuity.** [`activation_iff`](proofs/Amendments.lean#L274) characterizes activation for all finite modeled histories and any fixed delay. A gain requires a passing tally and a local up vote. Every intermediate observation must pass. A separate enable round requires a passing tally, a local up vote and arrival at or beyond the deadline. The local up vote can lapse between these endpoints without clearing the recorded majority if the tally continues to pass.
- **Loss and recovery.** A failing tally clears the record even at the deadline. [`reset_on_loss`](proofs/Amendments.lean#L175) shows that the remainder of the trace then behaves as a fresh start. [`regain_timestamp`](proofs/Amendments.lean#L343) proves a subsequent gain uses its own recording time. [`enabled_forever`](proofs/Amendments.lean#L168) proves the enabled state persists.
- **Timing.** The model keeps the voting observation time separate from the timestamp written when a gain is applied. [`default_activation_window`](proofs/Amendments.lean#L350) proves the enabling observation is at least **1,209,600 seconds** after the recorded gain under the two-week default. This concerns the observations in the history. It gives no assurance about unsampled intervals or wall-clock time.

## Why inclusion matters

[`proposal_interpreted`](proofs/Amendments.lean#L147) proves the effect of applying the proposed local action. [`flag_rules`](proofs/Amendments.lean#L131) shows how the separate ledger interpreter handles the two majority flags. It rejects contradictory flags, repeated gains and losses without a recorded majority. In this projection, an enable action carries neither flag. The timing and tally checks are part of the proposal policy. The ledger interpreter alone cannot establish the history theorem.

## Release source and assumptions

The correspondence to XRPLF/rippled 3.5.0 is manual.

| Subject | Reviewed code |
| --- | --- |
| Record refresh, expiry and availability | [TrustedVotes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/AmendmentTable.cpp#L168-L286) |
| Threshold, single-validator branch and voting policy | [AmendmentSet](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/AmendmentTable.cpp#L337-L369) and [doVoting](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/AmendmentTable.cpp#L819-L906) |
| Defaults and configuration | [SystemParameters.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SystemParameters.h#L73-L81) and [Config.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/core/detail/Config.cpp#L996-L1033) |
| Voting opportunity, observation time and proposal | [RCLConsensus.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/consensus/RCLConsensus.cpp#L357-L372) and [AmendmentTable.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/AmendmentTable.h#L160-L195) |
| Applied flags and recorded parent close time | [Change::applyAmendment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/system/Change.cpp#L202-L293) |

The model assumes one row per trusted validator, one position per amendment per validation and accurate inputs after filtering. Each round receives a refreshed snapshot. The cache theorem treats updates separately and does not establish the provenance of later snapshots. Count and time arithmetic assumes no machine overflow. [`timeout32_exact`](proofs/Amendments.lean#L32) checks the 32-bit timeout addition when it fits. Trust changes, network agreement, voting cadence, quorum gating, validation authentication, genesis, transaction admission and amendment-specific side effects remain outside the proof.

Run `lean -t 0 proofs/Amendments.lean` from the package root with Lean 4.19.0.
