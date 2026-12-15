# Validation agreement and proposal decisions

[Consensus.lean](proofs/Consensus.lean) contains 23 checked theorems for mathematical models of [XRPLF/rippled 3.5.0](https://github.com/XRPLF/rippled/tree/fc46e966d221aea0b78d9d3088c5c0be4151b79f). The C++ correspondence is a manual translation.

## What agreement means

Two observers collect full validations at the same ledger sequence. Let **L** and **R** be their effective sets of trusted identities after exclusions, **qL** and **qR** their required counts, and **F** the number of faulty identities in their intersection. The model uses a duplicate-free roster and Boolean membership, so each identity counts once per observer.

`validation_agreement` proves that their ledger IDs agree if both counts meet their thresholds and

```text
|L ∩ R| + qL + qR > |L| + |R| + F.
```

Two additional premises matter. Each nonfaulty identity must use one continuous, serialized sequence gate with a monotonic clock. Its counted validations must correspond to successful requests in that history within one local window of width at most the expiry time. Each identity can have its own window. The proof first establishes a common nonfaulty signer by counting, then applies the sequence invariant for arbitrary finite histories including rejected requests. No assumption directly asserts agreement of the two ledger IDs.

The default window is ten minutes. At exactly the boundary a repeated sequence is still rejected. `expiry_boundary` proves that one tick later the gate by itself can permit that sequence again. A validator restart, a second instance with the same key, or older validations may violate the history or timing premises. No live validator sets, signatures or clocks were inspected.

For example, two effective sets of 35, with quorum 28 each and at most seven shared faulty identities, need at least 22 identities in common **for this same-sequence result**. This is no recommendation for choosing a trust list. It gives no guarantee of compatible ancestry across different sequences, progress, or convergence under asynchronous delivery. The trust-list overlap requirements for those goals can differ.

## Rounding in the default quorum

The [source expression](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/ValidatorList.cpp#L1849-L1850) uses single precision. With 25 original members and 18 effective members, it gives **16**. Exact rational arithmetic gives **15**. The binary32 literal for 60% is 10066330 / 16777216. Multiplying by 25 rounds to 15.00000095367431640625, which rounds up to 16 in the ceiling operation. The seven excluded members equal the [local candidate limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/NegativeUNLVote.cpp#L241-L256) of [25% rounded up](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/NegativeUNLVote.h#L58-L61). This is an arithmetic input, with no claim that it occurred on the network.

The Lean binary32 model uses exact integer units of 2⁻²⁴ and rounds products to 24 significant bits with ties to even. For **0 ≤ effective ≤ original ≤ 65,535** it proves the following.

* The threshold is at least the maximum of the exact 80% and 60% ceilings, and at most one greater. If it differs, the original count is divisible by five and the effective count is at most three quarters of the original. The 80% term alone always matches.
* `default_agreement` combines this lower bound with the agreement proof. It suffices to use the exact rational thresholds in the overlap condition while requiring each observed count to meet its modeled binary32 threshold.

The 65,535 bound was chosen for this proof. The model assumes the shown binary32 constants and rounding mode. [quorum_check.cpp](quorum_check.cpp) cross-checks its integer arithmetic against transcribed C++ expressions. Across 65,536 inputs per term, the 80% term differed from rational arithmetic 0 times and the 60% term 5,454 times. Across the 525,825 pairs with original count at most 1,024, the maximum differed from rational arithmetic 31,353 times. Every comparison to the integer model passed. These inputs are unweighted and include cases beyond usual exclusions. The checker does not invoke a running server.

## Proposal results

`reached_iff`, `yes_iff`, `moved_on_iff` and `expired_iff` characterize the default proposal decision. With peers present and no stall, the integer percentage test is equivalent to five times adjusted agreements reaching four times adjusted participants. A proposing node adds itself to both counts. With no peers the inner test uses the strict 15-second timeout. With peers and a stall the inner test passes. The outer checks still apply the 1,950 ms minimum and low-participation delay. A positive proposal decision alone establishes no validation quorum.

## Source mapping and limits

| Model | Release code |
|---|---|
| Expiry, sequence state and use before signing | [SeqEnforcer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Validations.h#L72-L142), [local gate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Validations.h#L647-L651), [caller](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/consensus/RCLConsensus.cpp#L584-L591) |
| Trust and certificate premises | [full validations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Validations.h#L1095-L1108), [exclusion filter](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/ValidatorList.cpp#L2105-L2129), [acceptance gate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/LedgerMaster.cpp#L982-L1017) |
| Quorum and publisher arithmetic | [threshold branches](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/ValidatorList.cpp#L1762-L1850), [effective counts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/ValidatorList.cpp#L2012-L2029) |
| Proposal decision | [consensus tests](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/consensus/Consensus.cpp#L92-L247), [defaults](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/ConsensusParms.h#L69-L111), [caller](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Consensus.h#L1752-L1819) |

The proofs assume consistent identity and trust snapshots. They abstract cryptography, network transport, ledger construction, branch selection, cache updates, and the caller's possible handling of expiry. Counts and nonnegative elapsed times assume no machine overflow. The default theorem excludes standalone operation, overridden thresholds and disabled quorum. A separate arithmetic lemma characterizes the publisher disable test.

Run from this directory using Lean 4.19.0 and C++20.

```sh
lean --trust=0 proofs/Consensus.lean
c++ -std=c++20 -O2 -fno-fast-math quorum_check.cpp -o /tmp/xrpl-quorum-check
/tmp/xrpl-quorum-check
```
