# Executable transaction-map construction

[TreeInsert.lean](proofs/TreeInsert.lean) inserts a key and byte payload into an immutable SHAMap and builds transaction maps from lists of receipts. [build_eq](proofs/TreeInsert.lean#L66) proves that the executable function and [TxMap.build](TxMap.md) return the same optional tree for every list length, hash function and metadata function, including failure.

## What is proved

- [insert_eq](proofs/TreeInsert.lean#L51) establishes equality with a single insertion in the [Mutation](Mutation.md) model for every input tree. [duplicate_iff](proofs/TreeInsert.lean#L74) proves that an existing key is rejected. For a canonical input, [effects](proofs/TreeInsert.lean#L79) proves that a successful insertion preserves canonical form, stores the new value and leaves every other lookup unchanged.
- [addAll_iff](proofs/TreeInsert.lean#L112) characterizes success starting from a canonical tree. All incoming transaction IDs must be distinct and absent from the starting tree. From empty, [build_iff](proofs/TreeInsert.lean#L131) requires only distinct IDs. [repeated_id](proofs/TreeInsert.lean#L182) proves that two equal IDs anywhere in the list cause the whole builder to return no tree.
- [permutation](proofs/TreeInsert.lean#L141) proves equality of the optional tree after reordering a fixed collection of receipts while keeping the hash and metadata functions fixed. Reordering transaction execution or recalculating metadata indices can change those inputs.
- [build_effects](proofs/TreeInsert.lean#L152) gives canonical form and exact lookups for present and absent IDs. [built_of_valid](proofs/TreeInsert.lean#L172) adds the packet-validity and metadata-size premises to recover the full transaction-map guarantee, including completeness of generated proof paths.

## Implementation correspondence

The [insertion path](proofs/TreeInsert.lean#L8-L22) follows the selected branch and retains the old value to check for duplicates. It uses [TreeUpdate](TreeUpdate.md) to create the first populated root or split a leaf at the first unequal four-bit branch. This corresponds to the release's [branch selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapNodeID.cpp#L147-L168), [insertion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L736-L803) and [ancestor updates](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L109-L136).

[Ledger::rawTxInsert](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L597-L611) length-prefixes the transaction and metadata separately and inserts the payload under the transaction ID. A duplicate triggers a logic error there. The Lean model represents unsuccessful construction by `none`. Returning no tree does not establish rollback of writes in an external database.

## Audit and scope

All 15 named theorems passed Lean 4.19.0 at trust level zero with warnings treated as errors. The dependency audit found only `propext`, `Classical.choice` and `Quot.sound`. A separate execution check built 64 synthetic receipts in forward and reverse order, recovered every payload in both trees, rejected a repeated ID and confirmed absence of another key. It used a synthetic hash to force long shared prefixes.

The executable builder checks key uniqueness. It relies on the caller for admissible transactions, bounded metadata, the hash implementation and all required tree data. Equal IDs can arise from repeated inputs as well as collisions. The proofs do not establish cryptographic security, C++ equivalence, storage integrity, concurrency or memory behavior.
