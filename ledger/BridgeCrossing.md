# When do ordinary XRP bridge claims have matching commitments?

**[BridgeCrossing.combined](proofs/BridgeCrossing.lean) proves a conditional two-chain bound.** For a fixed native bridge, the sum of principal amounts of successful ordinary redemptions cannot exceed the sum of principal amounts of successful modeled source commitments. Each payout has a matching source event. No two payouts in that destination history use the same claim ID.

The theorem needs **two external assumptions about witnesses**. A faulty coalition has less weight than quorum in every relevant signer configuration. Each other eligible witness whose accepted report is relied on must report a real event in the modeled source history. There is no proof here that actual witnesses follow this policy or that either chain has reached finality.

[Witness statements](BridgeWitness.md) · [Transfers and rounding](BridgeAmount.md) · [Account creation](BridgeSetup.md) · [C++ comparisons](BridgeNative.md) · [Coverage](Coverage.md)

## The two computations

[BridgeCommitments.run](proofs/BridgeCommitments.lean) applies a sequence of native commitments to a source account map. The amount and door checks come from [BridgeLock](proofs/BridgeLock.lean). Only successful commitments emit events. `occurrence` locates each event between a concrete prefix and suffix and gives the source account debit, local door credit and the frame for every other account. The [transaction format](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L473-L480) includes the claim ID and optional other-chain destination. The [source transfer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L1855-L1966) does not itself check the remote claim row.

[BridgeSigned.run](proofs/BridgeSigned.lean) starts a destination history with a supplied account map, zero ordinary claim counter and no prior ordinary claim slots. It processes reservations, signed witness packets and owner redemptions against the evolving claim and balance state. It specializes [BridgePath](proofs/BridgePath.lean) to [the witness message and signature checks](proofs/BridgeSource.lean). The local bridge row is projected from the specification, current claim counter and supplied policy on each step. The caller supplies a consistent local side and configuration for a physical ledger interpretation.

| Operation | What the proof checks |
|---|---|
| [Reserve a claim ID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L1970-L2072) | [BridgeAllocate](proofs/BridgeAllocate.lean) checks the reward format and value, balance, reserve and insertion outcome. It records the owner, source, reward and directory page with an empty vote list. |
| [Receive an attestation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L833-L954) | [BridgeAuto](proofs/BridgeAuto.lean) checks the ordinary witness admission, current signer authority, source account and sending side. Automatic settlement requires quorum for the precise vote fields and a destination. |
| [Redeem as owner](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L1615-L1837) | [BridgeManual](proofs/BridgeManual.lean) checks ownership, existing destination, native issues, amount, direction and the current eligible weight. For a manual claim the quorum comparison ignores the previously attested destination. |
| [Finalize](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L604-L754) | [BridgePost](proofs/BridgePost.lean) executes transfers and rewards, then decides which writes survive. [BridgeStep](proofs/BridgeStep.lean) relates each payout to removal of one slot and derives the change in every balance. |

The [ordinary claim key](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L541-L552) contains the full bridge specification and a 64-bit sequence field before hashing. The allocator narrows the incremented sequence to 32 bits and rejects zero. [BridgeIDs](proofs/BridgeIDs.lean) proves the last available value cannot wrap into another allocation on a valid state. A consumed number remains absent on all later modeled edits. This proof uses one logical slot map per bridge. It assumes correct physical lookup and does not prove absence of digest collisions.

## Why the bound follows

1. [BridgeOrigin](proofs/BridgeOrigin.lean) tracks the origin of each vote across replacement and cleanup. After an empty start, each counted vote came from a submitted packet that passed the modeled signature checks. [BridgeQuorum](proofs/BridgeQuorum.lean) proves that the counted signer identities are distinct, currently eligible, and match the amount and direction. It preserves the claim number and source binding even though the stored vote omits those fields.
2. `Budget` bounds the sum of weights assigned to the supplied list of faulty signer accounts in each supplied signer map. `honest` obtains a voter outside that list even when the weight accumulator uses 32-bit modular arithmetic. It uses the fact that a sum reduced modulo 2³² cannot exceed the unreduced sum.
3. `Truthful` connects the accepted packet of such a voter to a successful source event. The event has the same ordinary claim ID, source, sending side, amount and attested destination. For automatic redemptions the actual destination must agree as well. The owner may choose a different destination on a manual redemption.
4. `backing` identifies the matching source transition. The no-reuse proof lets `amount_bound` charge distinct payouts to distinct source list positions. It permits extra source events and even repeated source IDs. The inequality counts nominal claim amounts. Rewards, common transaction fees and deposits outside these histories are excluded. In particular, a door paying itself can have a zero net balance change.

## A checked history

[BridgeTraceExample.funded](proofs/BridgeTraceExample.lean) instantiates the combined theorem. Two signers have weight one each and the quorum is two. One signer is included in the fault budget. The other signer's two reports correspond to source commitments of 100 and 80 drops. The test uses synthetic accounts and a fixed signature-verification answer.

| Step | Principal settled so far | Destination door | Claim owner | Result |
|---|---:|---:|---:|---|
| Start | 0 | 400 | 50 | No claim slots |
| First quorum | 100 | 300 | 44 | Automatic transfer to a new account |
| Second quorum | 100 | 300 | 44 | Owner has deposit restrictions. The votes remain stored. |
| Owner redemption | 180 | 220 | 118 | Owner receives 80 and funds a further six drops of rewards. |
| Two repeat attempts | 180 | 220 | 118 | Both return missing claim ID, code 171. |

The seven-drop pool per claim pays three drops to each of two witnesses with downward rounding. The owner retains the remainder. The [account-creation sequence](BridgeSetup.md) has a different policy for failures and a different counter. This ordinary-claim theorem does not cover its principal.

## What remains open

The theorem compares two finite histories. It establishes no temporal ordering between the chains and no guarantee that a source event was final before a payout. It does not guarantee that every commitment is redeemed. Identities, parsed fields, signature library functions, signer and bridge views, reserve calculations, directory responses, observed pre-fee balances and selected amendments are inputs. The balance equations cover native transfer effects after common fee handling. The model does not apply fee or sequence edits between those calls. Serialized SLE construction, optional field behavior, issued-asset transfers, the entire C++ server, amendments in a running network and the finality of real source ledgers remain open.
