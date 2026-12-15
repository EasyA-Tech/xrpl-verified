# Owner-count safety for native escrow traces

[EscrowCount.lean](proofs/EscrowCount.lean) imports [EscrowTrace](EscrowTrace.md). It derives per-step bounds for the projected owner counts from initial ledger conditions and the finite set of watched escrow keys. This discharges the owner-count side conditions of the escrow projection under those hypotheses.

## Invariant

Each ordinary unsponsored escrow without bytecode costs [one reserve unit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/EscrowHelpers.h#L587-L601). For an address A, `tracked` counts watched keys containing a live escrow created by A. The destination link contributes zero units, including in a self-escrow. `other` subtracts this number from A’s stored owner count. A missing account contributes zero stored units.

- `counted` requires every initial remainder to be nonnegative. This permits other owned objects and untracked escrows.
- `room` requires each initial remainder plus the number of distinct watched slots to be below 2³². This conservative sufficient bound allows one owner to occupy every watched slot. It can be stronger than necessary for a particular trace.
- `covered` from [EscrowTrace](EscrowTrace.md) includes every successfully changed key, fresh insertion slots, bounded creation references and the required accounts for balance accounting. The roster can include empty keys.

`reserve_invariant` proves that the remainder for every address stays exactly constant. Each successful [creation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCreate.cpp#L419-L441) raises the stored count and tracked count together. A [finish](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L415-L433) or [refund](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L110-L128) removes one unit from both. The [alternative finish ordering](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L475-L485) and [alternative cancel ordering](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L167-L175) have the same native projected effect.

## Consequences

`underflow_free` uses a live watched entry as evidence that at least one tracked unit belongs to its creator. `increment_fits` uses the empty watched slot and initial headroom to show that one more unit fits. `all_safe` proves that every successful change has an existing creator with a representable increment or positive bounded decrement. The arithmetic therefore stays inside the 32-bit domain of [the owner-count adjustment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/AccountRootHelpers.cpp#L55-L92).

`combined` adds these guarantees to conservation of the watched account balances plus locked XRP and consistency of the escrow references. The synthetic witnesses check a one-slot roster, issuance and both ways of releasing the same initial lock.

The proof concerns a trace of the modeled escrow actions. It assumes no concurrent owner-count changes by other transaction families. Sponsorship, bytecode-dependent increments, actual directory occupancy, the C++ adjustment implementation and machine-level reserve multiplication remain separate obligations.
