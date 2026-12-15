# Canonical transaction order and replay

**Result.** Given the same decoded transactions with distinct map keys, a fixed salt and identical starting state, the order in which transactions arrive does not change the modeled replay result. This holds for any deterministic transaction function, even if changing the order of execution would change the result.

The proof in [Ordering.lean](proofs/Ordering.lean) covers the ordering and retry models below. The claim depends on participants already having the same inputs. It does not establish how they agree on those inputs or whether real transaction execution is deterministic.

The [direct-payment extension](BookProof.md) computes the salt from the proposed SHAMap and the comparison keys from the payment bytes. It also covers the successful initial pass of the scheduler.

## Comparison and permutation

1. [`accountKey_injective`](proofs/Ordering.lean#L18) proves that appending 96 zero bits to a 160-bit account ID and XORing with a fixed 256-bit salt preserves distinctions between accounts.
2. [`before_iff`](proofs/Ordering.lean#L56) proves the branch comparator equals a comparison of mathematical integers below 2⁵⁴⁵. Their fields, in descending significance, are the salted account, a ticket indicator, the 32-bit sequence or ticket value and the 256-bit transaction ID. For one account, every sequence precedes every ticket. A tied sequence or ticket is resolved by transaction ID. [`account_interval`](proofs/Ordering.lean#L264) also gives the exact range of ranks for one account.
3. [`rank_eq_iff`](proofs/Ordering.lean#L232) characterizes a key tie. [`distinct_ids_suffice`](proofs/Ordering.lean#L256) proves that distinct transaction IDs imply distinct map keys. The payload is arbitrary. When two different payloads have the same map key, the model gives no insertion-order guarantee.
4. [`canon_strict`](proofs/Ordering.lean#L119) and [`canon_invariant`](proofs/Ordering.lean#L127) establish a strictly increasing, permutation-independent traversal. Lean uses merge sort on the list of transactions to represent sorted map traversal. The connection to the release assumes the C++ map contains the given elements exactly once and iterates in comparator order. The proof does not cover the standard library implementation.

## Applying transactions

[`replay_invariant`](proofs/Ordering.lean#L137) covers a single deterministic fold. [`run_invariant`](proofs/Ordering.lean#L216) includes first-pass skipping of existing transactions, up to three passes, the retry flag, success counts and early stopping. Every attempt returns a state and a success, drop or retry decision. Drops combine failures and caught exceptions. An explicit failure log can be carried in the state. The model uses natural numbers for counters.

[`passes_bound`](proofs/Ordering.lean#L195) proves that the pending transactions are a subsequence of the original traversal and that successes plus pending transactions never exceed the input count. [`run_bound`](proofs/Ordering.lean#L223) shows the remaining transactions are still strictly ordered. These statements allow some transactions to remain pending.

## Reviewed source

The release-to-model mapping is manual. All links point to XRPLF/rippled 3.5.0.

- [CanonicalTXSet.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/CanonicalTXSet.cpp#L21-L54) defines the comparator, salt and insertion. [The account boundaries](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/CanonicalTXSet.cpp#L87-L103) motivate the rank interval. The proof excludes iterator mutation, pop operations and account erasure.
- [BaseUInt comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L590-L609) supplies the big-endian byte-order assumption. [SeqProxy comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SeqProxy.h#L108-L137) motivates the 33-bit ordering.
- [RCLConsensus.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/consensus/RCLConsensus.cpp#L498-L527) selects the set hash and decodes transactions. The salt and decoding results are inputs to the proof. Hashing, collision resistance and unpredictability are outside it.
- [BuildLedger.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/BuildLedger.cpp#L119-L195) controls the passes. [OpenLedger.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/OpenLedger.h#L27-L33) sets the pass limits. The modeled caller supplies deterministic outcomes, including prior transaction existence and any exception handling.

Run `lean -t 0 proofs/Ordering.lean` from the package root with Lean 4.19.0.
