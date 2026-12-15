# From eligible orders to the amounts consumed

A book step computes the required input in [reverse](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1295-L1417) and recomputes the available output in [forward order](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1419-L1603). The proof composes the [filtered order stream](Stream.md), [trading policy](StepPolicy.md) and [book iterator](BookStep.md) with these two amount calculations. It uses nonnegative integral XRP or MPT amounts and a target below 2⁶³.

## The amount proof

* [StepTotal](proofs/StepTotal.lean) proves the checked, sorted sum equals the mathematical sum when it fits. Given individually representable terms, overflow is equivalent to a total of at least 2⁶³. The proof uses nonnegativity and cannot be applied to a sum that permits cancellation.
* [StepPass](proofs/StepPass.lean) represents offers, clipping, fees, the reverse cache, callbacks, arithmetic exceptions and checked addition. The MPTokensV2 setting controls skipping arithmetic exceptions. A failed checked sum has its own dry result.
* [StepBounds](proofs/StepBounds.lean) proves the local bounds after each accepted call. [StepLedger](proofs/StepLedger.lean) lifts them to any finite list. Both totals are representable, increase monotonically and equal the sums of the corresponding consumed quantities. Reverse output cannot exceed demand. Forward input cannot exceed the budget. Keys and rates occur in callback order with multiplicity.
* [StepCache](proofs/StepCache.lean) characterizes exactly when forward recalculation replaces a provisional amount. Output must overshoot the cache without overspending its input. Repricing at the remaining cached output must then use precisely the input left. For [validation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookStep.cpp#L1605-L1642), the two [integral comparisons](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L558-L570) both have to agree. A mismatch returns the recomputed output. The separate [IOU comparison](StepNear.md) handles signed mantissas and binary64 rounding.

## Which order supplied the amount?

[StepDrive](proofs/StepDrive.lean) computes the callback reply from the prefix already processed. [StepJoint](proofs/StepJoint.lean) and [StepRoute](proofs/StepRoute.lean) prove that the iterator follows these replies, including the optional pool offer. The construction preserves the underlying offer observations. A terminal amount decision occurs on the final callback.

[StepProof](proofs/StepProof.lean) proves that every adjusted call taken has an original candidate at the selected quality with the same key and charge rates. Two taken calls have witnesses at the same quality. [StepBudget](proofs/StepBudget.lean) adds the stream condition. Given a chain of completed observations with a common counter and a keyless pool offer, each keyed consumption has an eligible ledger entry that passed policy and quality checks. The number of keyed callbacks is bounded by the ending counter, itself bounded by the stream limit.

In [StepSample](proofs/StepSample.lean), the orders offer 30 and 70 token units at one drop each. A request for 47 takes 30 from the first and 17 from the second. At a ten percent fee rounded up per order the owners give 33 and 19. Both passes agree on 47 drops and 47 units. [StepComplete](proofs/StepComplete.lean) supplies the two stream witnesses and proves the count and total fee of five units.

## Scope and replay

The proof takes successful consumption, the fully consumed flag, arithmetic helper results and stream observations as inputs. The sample supplies explicit parity clipping and integral fee arithmetic. The model records a negative remaining cache correction separately, outside the nonnegative profile. Its optional cache projection also maps unhandled arithmetic errors to absence. Only a missing prior cache and the caught flow exception are modeled as ordinary validation failures with zero output on those branches. An uncaught arithmetic exception must be handled separately.

The [iterator comparison](BookStepNative.md) and [amount comparison](PassNative.md) exercise extracted release methods with synthetic data. They do not prove that all observations arise from the same ledger, that asset transfers succeed, or that the ledger writes, exceptions and surrounding path engine implement these models for every input.
