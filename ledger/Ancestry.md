# Cross-height consistency under changing trust sets

[Ancestry.lean](proofs/Ancestry.lean) adds 22 theorems for the XRP Ledger 3.5.0 model. It imports the [header and state commitment proof](proofs/Finality.lean), which uses the [validation quorum](Consensus.md) and [SHAMap](SHAMap.md) results.

**What follows from the model** — Select an observed certificate at height A. Under the premises below, every observed certificate at a height at least A has exactly the same headers from height 1 through A. For a specified state key and historical height in that interval, both histories also give equal lookup results under the SHAMap collision premise. The state at a later height can change.

Here a certificate is one observer's collection of enough counted full validations for a ledger. It includes the observer's effective trust set, threshold and ledger history. The model allows different observers to have different sets and thresholds at every height.

## Premises of the main result

| Premise | What must be established for any application |
|---|---|
| Genuine observations | Counts use distinct identities, meet the applicable threshold, and reflect authenticated full validations. Nonfaulty validations at the same height are backed by one serialized gate history per signer in a common local expiry window. Fault labels must cover the behavior seen across observations at that height. |
| Histories | Each observed history has consecutively numbered headers, valid parent links and an ordinary recent-hash vector computed by the modeled update rule. The header hash has no collisions on compared preimages at matching heights. |
| Agreement at A | Every observed certificate at height A connects to the selected one through a finite sequence of observed certificates at that same height. Each adjacent pair meets the [strict honest-overlap inequality](Consensus.md). The edges depend on counts and trust membership. They place no equality requirement on the ledger IDs. |
| Later information | At each later certificate, count the union of faulty and uninformed identities in its effective trust set. That union must be **strictly smaller than its quorum**. The proof therefore finds at least one informed nonfaulty signer in every counted quorum. |
| Earlier checkpoint | At signing, each such signer has passed the local compatibility comparison against a genuine certificate in the observation family. Its height is at least A, strictly below the new height and no more than 256 ledgers back. Different signers can use different checkpoints. Agreement with the anchor is derived by induction. |

The observation family must include the earlier certificates invoked by the premises. The model assumes the needed information arrived in time. It supplies no proof that actual message delivery, ledger acquisition, trust updates, or restarts preserve those conditions.

## How the proof works

1. **Agreement at the selected height.** `connected_agreement` applies the same-height quorum theorem on each overlap edge. Equality propagates through the chain of observations. `prefix_of_match` walks parent links backward using header encoding injectivity.
2. **Availability before comparison.** `recent_correct` proves by induction that eviction of the oldest hash and append of the newest preserve all 256 most recent entries when present. `available` uses the parent directly at distance one and proves the reverse index retrieves the requested ancestor at distances two through 256. This matters because the modeled comparison accepts a missing hash. The theorem establishes an actual lookup in its stated range.
3. **A shorter certificate.** `counted_witness` uses the fault and information budget to obtain a counted informed signer. Its passed comparison identifies a prior header in the candidate. `checked_extension` binds all predecessors through that checkpoint. `certificate_step` extracts this shorter certificate without requiring an overlapping signer between different heights.
4. **Repeated application.** `cross_height` uses strong induction on the later height. The overall gap may exceed 256 provided every comparison step has an eligible earlier checkpoint within range. `historical_lookup` carries the result to the earlier state tree.
5. **Consistency of the premises.** `disjoint_witness` constructs two abstract observations at heights 1 and 2 with disjoint one-member trust sets, actual gate histories and a checked parent link. This demonstrates satisfiability of the model for an arbitrary hash function. It has no bearing on whether such trust sets should be used in production.

For example, if an observed quorum requires 28 signatures among 35 identities, no more than 27 members may be faulty or uninformed in total for the later-information argument to work. This count guarantees one informed honest signer only. The separate anchor-overlap and checkpoint premises still apply.

## Local preferred-ledger decision

The independent `margin_iff` lemma characterizes the child comparison in a fork of the ledger trie. Children are ranked by branch support and then by starting ID. The implementation adds one to the margin when the leader has the larger ID. The resulting decision to descend is equivalent to the leader still ranking first when all uncommitted support goes to the runner-up.

`stable_choice` covers any allocation of the outstanding support to the leader and another known competitor, holding existing support fixed. With a positive runner-up count, `against_new_branch` shows that even giving all outstanding votes to a new branch cannot match the leader's original count. These results assume the ranking and counts supplied to this step are correct and arithmetic fits the source widths. They do not prove that observers rank the same branches, that votes remain fixed, or that the full trie walk and fallback policies converge.

## Release mapping

| Model component | Source in the pinned release |
|---|---|
| Signing after local compatibility | [RCLConsensus.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/consensus/RCLConsensus.cpp#L584-L590), [LedgerMaster.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/LedgerMaster.cpp#L186-L205) |
| Earlier checkpoint comparisons | [both areCompatible overloads](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L271-L367), [quorum observation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/LedgerMaster.cpp#L928-L947) |
| Recent hashes | [ordinary list update](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L940-L968), [hashOfSeq](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L382-L414), [hashAt](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/entries/LedgerHashesEntry.h#L49-L59) |
| Preferred branch | [LedgerTrie child comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/LedgerTrie.h#L726-L769), [selection policies](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Validations.h#L894-L954) |

The mapping is manual. The proof covers the earlier-checkpoint branch within the ordinary history window. Sparse historical entries, missing data, checkpoint provenance, cache semantics, full ledger construction, consensus scheduling and source-to-model refinement remain open. The local preference lemmas are separate from the certificate theorem. A safety result for this model does not establish unconditional network safety or liveness.

## Replay

From the proofs directory with Lean 4.19.0, use an empty build directory.

```sh
cd proofs
cache=$(mktemp -d)
export LEAN_PATH="$cache"
for module in Consensus SHAMap Finality Ancestry
do
  lean --trust=0 -DwarningAsError=true -o "$cache/$module.olean" "$module.lean" || exit 1
done
```
