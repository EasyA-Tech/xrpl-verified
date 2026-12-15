# How a payment chooses and combines paths

The payment proof starts with an indexed set of non-null strands. Each strand is a chain of steps, each pass tries strands in order, and one payment can use several passes. The proof concerns nonnegative integral XRP and MPT amounts. It models working views by identifiers. [Flow.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/Flow.cpp#L21-L40) applies the working view only on success.

## Execution and selection

[FlowRound](proofs/FlowRound.lean) computes the [active queue](StrandSelect.md), the output request and the gate for each attempted path. [FlowPriority](proofs/FlowPriority.lean) proves an exact prefix criterion for the [scan](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L740-L839). The first acceptable nonzero fill wins. An earlier dry candidate that triggers reranking ends the pass first. There is no guarantee that the best observed upper bound yields the best realized price.

[FlowEngine](proofs/FlowEngine.lean) normalizes a negative SendMax to absence. A present zero prevents another pass. The model counts the offers from all attempted strands, including failed ones, applies the winning view and then processes the [ordered removals](FlowCleanup.md). The first pass has no prior fill. On later passes the cleanup amendment can keep a removal out of the failure list when a prior fill changed funds or authorization. If a checked sum fails before application, the current pass does not contribute new cleanup.

## Termination and accounting

[FlowHistory](proofs/FlowHistory.lean) proves that every execution has a history of completed passes. A timeout after the [preincrement test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L675-L740) requires exactly **999 completed passes** and a positive remaining request. [FlowBudget](proofs/FlowBudget.lean) distinguishes the 1,500-offer threshold from a hard bound on the number visited. A dry retry can take the count to 1,500 or higher. At most one more pass can then complete provided the unsigned counter cannot wrap. The proof gives an explicit sufficient bound for these two passes. The executable counter always uses reduction modulo 2³².

[FlowAccounting](proofs/FlowAccounting.lean) gives a receipt for each fill and proves exact sums, chronological ordering, positive output, the slot of origin and the quality condition. [FlowSums](proofs/FlowSums.lean) proves equivalence to checked, sorted summation for individually representable amounts. With a send limit the saved input total stays representable. Without one, the final checked input sum can fail after earlier views were applied locally.

[FlowStrand](proofs/FlowStrand.lean) instantiates the observations with [single-strand executions](Strand.md). The amount bound uses cache coherence, reverse output bounded by demand, forward output bounded by the earlier cache and a non-increasing input cost on a first-step output retry. [FlowCap](proofs/FlowCap.lean) proves that under these conditions, with representable limits, early sum overflow cannot occur. The output cannot overshoot the request. This result does not extend to all issued-currency rounding.

## What leaves the payment

[FlowFinish](proofs/FlowFinish.lean) characterizes the [completion tests](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StrandFlow.h#L897-L970). A full payment requires exact delivery. Under fixFillOrKill, a buy with partial fills disabled needs all requested output while a sell must spend all available input. Before that amendment, both crossing modes test remaining input. The latter test assumes the release's asserted send limit is present for normal use. A partial payment with positive demand requires nonzero delivery. The model tests the actual totals even when the loop guard used a remainder clipped at zero.

[FlowOutcome](proofs/FlowOutcome.lean) proves that success publishes the final view and an empty removal list. Every failure leaves the starting view and reports the failure removals. A partial-result error reports the amounts reached. Timeout, dry and overshoot errors report zero quantities. See the [typed entry point and crossing](FlowInterface.md).

## Worked executions

[FlowExample](proofs/FlowExample.lean) proves four cases by reduction and preceding lemmas.

* The [two sample orders](StepProof.md) supply 47 units for 47 drops. Their book pass runs through one strand, the payment loop and successful publication to view 4.
* Two fills on one strand carry the post-cleanup working view from the first into the second.
* A failed attempt lists key 3 at the 1,500-offer boundary. One more pass fills only one of two units and lists key 4. The caller receives the partial amounts and both keys, retaining the base view.
* Two inputs of 2⁶² fit individually. Their unrestricted total of 2⁶³ fails at the final sum. The caller receives zero amounts, the base view and both cleanup keys.

The last three fixtures use synthetic response and view functions. The [strand comparison](StrandNative.md) and [multi-path comparison](FlowNative.md) check separate extracted release routines. Sandbox tokens, rate observations, AMM effects, step contracts and actual state mutations remain boundaries of this proof. In particular the payment result alone cannot establish conservation of every caller's ledger balances.
