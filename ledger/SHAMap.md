# Account-state SHAMap commitments

[SHAMap.lean](proofs/SHAMap.lean) contains 22 checked theorems. The model addresses a specific question. If two observers use the same state root, what would have to happen for them to obtain different results for the same key?

**The two modeled walks must contain either a collision between distinct hash inputs or a nonempty node whose digest is all zero.** The second case matters because an empty branch uses zero directly. `binding_reduction` proves this implication for every hash function. `false_proof_reduction` gives the same implication for an accepted membership proof that disagrees with the tree. These are reductions to hash properties, with no claim of proving the security of SHA-512Half.

## Proof steps

1. Each 256-bit key comprises 32 bytes. Branch selection reads the high four bits then the low four bits. `byte_reconstruction` recovers every byte from its two branch numbers. `key_binding` proves that all 64 decisions together determine the key.
2. A state leaf commits to bytes `4d 4c 4e 00`, the payload and the 32-byte key. A populated inner node commits to `4d 49 4e 00` followed by sixteen ordered 32-byte digests. `encode_injective` proves that the resulting byte string uniquely identifies the modeled node. This result includes arbitrary payload lengths.
3. The proof path verifier checks the expected hash at each node, selects the corresponding child and checks the terminal key. `wire_shape` proves that acceptance requires one to 65 decoded nodes and a matching first leaf in wire order. `complete` proves that the tree's own decoded walk verifies to its lookup result for every hash function.
4. `sound` and `path_binding` show that an accepted proof agrees with the actual lookup and traverses the same nodes, conditional on no distinct nodes across the two paths having equal digests. `lookup_binding` covers both membership and absence. The two reduction theorems make the consequences of violating that condition explicit.

## Correspondence to rippled 3.5.0

| Modeled rule | Pinned implementation |
|---|---|
| Branch and depth | [selectBranch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapNodeID.cpp#L147-L168), [depth limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/SHAMap.h#L162-L172) |
| Hash domains and leaf order | [hash prefixes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/HashPrefix.h#L11-L54), [account-state leaf](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/SHAMapAccountStateLeafNode.h#L51-L71) |
| Inner hash and empty branches | [updateHash](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapInnerNode.cpp#L197-L222), [ordered children](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/detail/TaggedPointer.ipp#L149-L175) |
| Lookup and decoded paths | [walk and findKey](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMap.cpp#L138-L176), [getProofPath and verifyProofPath](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapSync.cpp#L866-L953) |

## Trust boundary

This is a manual translation for account-state trees. It assumes correct parsing and normalized nodes with populated inner branches, correct ordering and byte representation, and an authentic root. The empty tree or absent branch is a separate marker. The model uses mathematical division and remainder for the source's bit operations. It declines to descend past depth 64. On an absent key its internal walk can end at an empty marker, whereas the server does not issue a membership proof for absence. The model returns the payload on successful verification so the theorem can state its exact value. The C++ verifier returns a Boolean.

This module omits compressed wire decoding, parser behavior, database retrieval, synchronization, caching, concurrency and implementation of the hash primitive. Separate modules treat [mutation](Mutation.md) and [transaction trees](TxMap.md). Key and digest equality in the proofs use classical logic. There is no C++ refinement theorem.

Run `lean --trust=0 proofs/SHAMap.lean` from this directory with Lean 4.19.0.
