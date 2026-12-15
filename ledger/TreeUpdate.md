# Executable SHAMap lookups and replacements

[TreeUpdate.lean](proofs/TreeUpdate.lean) implements executable lookups, existing-key replacements and small initial trees. It proves equality with the [SHAMap](SHAMap.md) lookup and [Mutation](Mutation.md) journal models. The lookup and replacement equalities hold for every input tree. The shape and persistence guarantees require a canonical initial tree.

## Executable operations

| Operation | Verified result |
| --- | --- |
| [get](proofs/TreeUpdate.lean#L51) | Returns the same optional payload as lookup at depth zero. [sameKey_iff](proofs/TreeUpdate.lean#L41) compares all 32 bytes. |
| [update](proofs/TreeUpdate.lean#L82) | Equals a single update journal, including its failure result. [update_exists](proofs/TreeUpdate.lean#L174) characterizes success by an existing payload. |
| [updateTwo](proofs/TreeUpdate.lean#L87) | Equals the ordered two-update journal even for repeated keys or a missing key. A failed second update returns no result tree. |
| [getRow and updateRow](proofs/TreeUpdate.lean#L158-L172) | A read succeeds exactly for an existing valid [RootCodec](RootCodec.md) encoding. A typed update requires a valid replacement and an existing key. |
| [pair](proofs/TreeUpdate.lean#L140-L156) | For **distinct keys**, builds exactly the canonical tree of two inserts into the empty tree. The keys can differ only in their final nibble. Equal keys are outside this constructor's contract. |
| [singleton](proofs/TreeUpdate.lean#L93) and [transaction](proofs/TreeUpdate.lean#L220-L229) | Build an inner root with one populated branch. The transaction specialization equals [TxMap.build](TxMap.md) for one receipt with the supplied hash and metadata. |

[patch](proofs/TreeUpdate.lean#L18-L26) descends only the selected branch. A matching leaf is replaced and its ancestors are rebuilt, retaining all other children. There is no split, removal or compaction during replacement. [update_effects](proofs/TreeUpdate.lean#L178), [updateRow_effects](proofs/TreeUpdate.lean#L189) and [updateTwo_rows](proofs/TreeUpdate.lean#L207) prove canonicality, exact new payloads or decoded records, and preservation of other lookups.

## Release correspondence

- [Branch selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapNodeID.cpp#L147-L168), [key traversal](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L138-L177) and [peekItem](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L571-L580) describe lookup in rippled 3.5.0.
- [updateGiveItem](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L824-L862) checks a matching key and node type. [setItem](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapLeafNode.cpp#L46-L57) reports whether the hash changed. [dirtyUp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L109-L136) repairs links along the visited path.
- [addGiveItem](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L736-L803) inserts at a vacant branch or splits a leaf at the first different branch. The executable constructors cover one and two inserts from empty.

## Audit and limits

All 22 named theorems passed Lean 4.19.0 at trust level zero with warnings treated as errors. The audit reported only `propext`, `Classical.choice` and `Quot.sound`. A separate execution check used two 256-bit keys differing only at the last nibble, replaced two encoded AccountRoots, recovered both expected balances and confirmed missing-key reads and updates returned no result.

The functions operate on a supplied immutable tree with all required branches available. They make no assertion about C++ memory, hash caches, persistent storage, database failures or concurrent access. The raw update accepts arbitrary bytes, and the typed update checks the replacement's profile. Verifying the prior record type, address-to-key relation and permission to modify it remains the caller's responsibility. The single-transaction constructor supplies no cryptographic assurance about its input hash.
