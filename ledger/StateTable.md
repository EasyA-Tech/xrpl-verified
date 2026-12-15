# From ledger edits to the XRP invariant journal

[How a selected view pays its fee](InvariantAccounting.md)

For every successful history of the modeled `ApplyStateTable`, Lean derives the callbacks that a visitor receives, including the retained payload of each deletion. **The same unvisited entries complete both the before and the after snapshot.** This supplies the frame required by [Accounting](Accounting.md). The frame follows from the action logic even for histories that fail the XRP checks.

## Main result

In [StateJournal](proofs/StateJournal.lean), `valid_history` starts with `StateTable.run b ops = some t`. Choose any list of additional keys. The domain `ks` contains those keys and every key mentioned by a command, sorted and deduplicated. Let `cs = visits b t ks` and `frame = stable b t ks`. Lean proves both multiset identities, where `~` means list permutation.

```
snapshot b ks            ~ Accounting.oldEntries cs ++ frame
snapshot (result b t) ks ~ Accounting.newEntries cs ++ frame
```

The domain covers every active key. Each key outside it retains its base value. The frame retains multiplicity even when distinct keys store equal projected entries. `journal` gives the same identities after taking the changes from keyed events. `same_events` proves exact equality of the callback lists for any choice of extra keys, including duplicates. To read either snapshot as all ledger holdings, include every occupied base key. Without that premise the equality concerns the selected domain and the external pointwise frame.

`from_history` constructs an `Accounting.Commit` if the generated journal passes `Accounting.accepts` at the sum of the destruction calls and the stated fee authorization. `supply` also handles a separately supplied checked fee equal to the amount destroyed. `acceptance` and `magnitude` relate the local checks and running sum to the difference in snapshot totals. The accounting result includes account, unclaimed channel, native escrow and prepaid sponsorship holdings as specified in [Accounting](Accounting.md).

For a sequence of accepted tables using one fixed duplicate-free covering roster, `trace`, `history_accounting` and `history_frame` prove additive conservation, fee bounds, preservation of initially valid account balances and unchanged lookups outside the roster. Each step starts afresh over the preceding applied state. `Accepted` requires enough header drops for that step. `history_drops` also assumes an initial header between zero and the XRP cap and proves a nonnegative final header and exact checked subtraction of the aggregate fee.

## Action and execution model

[StateCell](proofs/StateCell.lean) models a missing slot and the four [release actions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/detail/ApplyStateTable.h#L29-L54). An item pairs the XRP projection of an SLE with an identity token. A missing slot consults the immutable base. A cached slot refers to a mutable copy. `write` represents a field change on the retained object, separate from the method that announces an update.

| Operation | Modeled effect and pinned source |
| --- | --- |
| Read, existence, peek | [Existence](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L301-L319) and [read and peek](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L406-L460) honor erasure and a supplied keylet type test. A successful first peek caches a copy. Further matching peeks reuse it. |
| Erase | [Ordinary erase](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L462-L484) checks identity. [Raw erase](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L486-L509) can introduce a slot and replace the retained payload. Either erase cancels a pending insertion. |
| Insert | [Insertion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L511-L542) after deletion creates a modification relative to the original base. An occupied cache, insertion or modification is rejected. |
| Replace, update | [Replacement and update](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L544-L594) promote a cache to a modification, preserve an insertion and reject erased entries. Update checks identity. |
| Destroy | [The table accumulates drops](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L596-L600). The model restricts inputs to nonnegative, representable amounts and uses checked addition. It excludes the [amendment-dependent overflow path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XRPAmount.cpp#L12-L24). |

`dispatch` represents local branches, including missing and foreign handles, wrong actions and double deletion. `checked` adds caller requirements for key existence. In particular the raw insertion of a new slot requires an absent key, and raw deletion or replacement requires a present key. `guard_example` distinguishes a caller failure from the local action logic. `Valid` records the possible relationship of each action to original key presence. It follows by induction from successful execution.

`registered` requires any surviving cache to agree with its base in the projected fields. `visible_iff` proves this is precisely when pending reads agree with the applied projection. An unannounced cache mutation may therefore change a read, while both raw application and the visitor ignore the cache. The frame proof uses applied state and needs no registration premise. `announced` recovers the read-view statement when registration holds.

[StateTable](proofs/StateTable.lean) uses 32-byte keys. `replay_iff` characterizes successful execution from a valid table by the success of all per-key histories, nonnegative destruction calls and room for the final signed 64-bit sum. `rearrange` allows reordering when the per-key operation lists and total charges agree under the stated burn conditions. This concerns fixed commands and payloads. Reads that influence subsequent commands must be resolved first.

The [visitor and size calculation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L64-L110) skip caches. A modification generates a callback even when the value is unchanged. Deletions pass the original entry, the retained final object and a deletion flag. The live after snapshot omits that object. The [context passes its base view](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/ApplyContext.cpp#L72-L76) to the visitor. `visit_order` proves strict unsigned lexicographic order, corresponding to [the key comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L590-L609). `event_iff`, `event_unique` and `visit_size` give membership, uniqueness of callback keys and the count.

## Nested application

[StatePush](proofs/StatePush.lean) implements [raw application](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L40-L62) to another overlay through the [forwarded view methods](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyViewBase.cpp#L117-L165). `flush` sends accumulated destruction first, followed by raw erase, insert or replace for each active child key. `replay_flush` proves exact equality to the cell-by-cell combined table for any duplicate-free covering order, with a valid parent, a valid child over parent reads and room for their combined drops. `replay_from_history` instantiates this with two successful histories and sorted child keys. `flush_initial` gives the applied state and exact charge for a fresh destination over the same base.

With a registered parent, `merge_result` proves that the combined result is the child's applied result over parent reads. `merged_commit` also uses a common covering roster, acceptance of each journal, and a combined fee strictly below the XRP cap. It proves a single accounting commit for the actual forwarded table. The proof transfers the balance and clean-deletion tests through action coalescing and adds the two conservation equations. The sum of authorizations is an arithmetic bound only. The theorem does not authorize a single transaction or require the server to run invariant checks at every nested level.

## Concrete witness

[StateExample](proofs/StateExample.lean) proves a synthetic history over seven keys, with two burns across a parent and child. It uses ordinary Lean reduction and proofs over the sorted domain.

| Key | Base | Parent result | Parent visitor |
| --- | --- | --- | --- |
| 1 | Account 100 | Account 78 | Peek, write and update produce a modification |
| 2 | Account 20 | Account 70 | Erase then reinsert produces a modification |
| 3 | Escrow 30 | Absent | Deletion retains the escrow payload |
| 4 | Account 7 | Account 7 | Cache only, in frame |
| 5 | Absent | Absent | Insert then erase cancels |
| 6 | Account 9 | Account 9 | Extra key, in frame |
| 7 | Other | Other | Equal-value replacement still produces a callback |

The four callbacks cover 150 drops before and 148 after. The common frame contains 16. `commit` proves the change from 166 to 164 with a charge of two. The child restores key 3 as an escrow of one, reduces both changed accounts by one each and destroys one drop. `nested` proves that forwarding it gives a combined accounting commit from 166 to 163. `rejected` covers a caller-contract violation, a foreign identity token, charge overflow, fee mismatch and insufficient fee authorization. This is a table-level fixture with invented balances and commands.

## Conditions for applying the result to rippled 3.5.0

- The model assumes a stable base, correct SLE keys, accurate type checks, identity tokens reflecting pointer equality, and complete reporting of relevant field changes. Handle provenance, prior peeks, freshness, ownership, lifetime and freedom from unmodeled aliases are external [ApplyView obligations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/ApplyView.h#L135-L159) described in [the method contracts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/ApplyView.h#L188-L261) and [RawView](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/RawView.h#L26-L72). Successful model execution checks only the indicated identity, action, existence and arithmetic conditions.
- `Accounting.accepts` covers selected [fee, net XRP and balance checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L99-L282) and requires zero final balances on deleted accounts. Applying that last test to the release assumes consistent object types and [enforcement of clean account deletion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L484-L539). Other invariant checks remain separate. `bounded_accumulation` shows signed 128-bit accumulator safety given fewer than 2⁶⁴ callbacks and every projected debit and credit within plus or minus the XRP cap. Monetary equalities otherwise use mathematical integers.
- The [closed-ledger path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1800) checks the selected outcome and destroys a nonzero fee before applying the table. The model's burn must match the surviving checked fee. `checked_burn` establishes exact [header subtraction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/Ledger.h#L236-L240) given sufficient funds and a header at most the XRP cap. Resets, [oversize metadata, dry runs and discard](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1802-L1834) determine which table, if any, survives.
- This is a manually specified projection. It excludes C++ memory semantics, [successor iteration](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L321-L404), serialization, metadata-only [additional threaded entries](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L638-L681) and [transaction insertion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L262-L295). The [metadata loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L134-L156) can skip equal modifications even though the invariant visitor includes them. Using the projected result for an entire close requires separate justification that additional writes preserve the projection.
