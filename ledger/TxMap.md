# Transaction and metadata commitments

The [measured construction](Measured.md) specializes this map to position-indexed metadata and recovers the committed order under explicit assumptions. The general map below accepts opaque metadata.

[TxMap.lean](proofs/TxMap.lean) contains 24 theorems about the closed-ledger transaction tree for a [mixed payment history](Settlement.md). **Every committed signed packet and its supplied metadata bytes can be inserted, looked up and verified against the resulting root**, assuming bounded metadata, a canonical starting account tree, a consistent projected account codec and no transaction-ID collision among the packets in that history. Discarded attempts have no receipt or insertion.

Metadata is an arbitrary byte string supplied for each receipt, with a maximum length of 918,744 bytes. These proofs bind the bytes. They do not show that the bytes are well-formed metadata, name the right result, encode the actual fee or identify the execution order.

## Bytes committed

Let `W` be the [encoded signed packet](proofs/PaymentPacket.lean), `M` the supplied metadata, `VL(X)` the [length prefix](proofs/Codec.lean) for byte string `X`, and `H` an arbitrary function returning 32 bytes. The following expressions concatenate bytes. Each four-byte tag ends in a zero byte.

| Value | Expression | Source at release 3.5.0 |
| --- | --- | --- |
| Transaction ID | `H(TXN\0 ++ W)` | [STTx.cpp 78–97](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L78-L97), [STObject.cpp 372–379](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L372-L379) |
| Stored payload | `VL(W) ++ W ++ VL(M) ++ M` | [Ledger.cpp 598–611](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L598-L611), [Serializer.cpp 180–208](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L180-L208) |
| Transaction leaf | `H(SND\0 ++ payload ++ ID)` | [SHAMapTxPlusMetaLeafNode.h 51–71](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/SHAMapTxPlusMetaLeafNode.h#L51-L71) |
| Nonempty inner node | `H(MIN\0 ++ 16 ordered child digests)` | [SHAMapInnerNode.cpp 196–209](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapInnerNode.cpp#L196-L209) |

The [prefix constants](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/HashPrefix.h#L25-L54) distinguish transaction IDs, leaves and inner nodes. `txHash` reuses the [SHAMap](SHAMap.md) algorithms by replacing the account leaf tag `MLN\0` with `SND\0` at the start of a leaf preimage. It preserves inner preimages. An empty tree uses the zero digest directly. `node_injective` proves that the resulting node encodings remain unambiguous. `raw_exact` and `payload_exact` prove conversion to bytes preserves the restricted signed wire data and its framing. `payload_binding` uses the prefix-free length codec twice to separate the original packet bytes from the metadata uniquely.

## What can disagree

* `build_chain` derives distinct IDs from the history’s duplicate-free committed packet bytes and the local `IDs` premise. It uses [insertion proofs](Mutation.md) to obtain a canonical transaction tree, verified membership paths and absence of any other keys. `failure_collision` removes the ID premise. If modeled insertion fails for the bounded history, two different committed signed packets have distinct transaction-ID preimages hashing to the same key.
* `proof_binding` considers an arbitrary accepted, decoded path for a valid packet and bounded metadata. Either the packet and metadata are present at the queried ID or the path and tree exhibit a hash exception. `root_binding` gives the analogous statement for equal roots. A hash exception means a nonempty node hashes to zero or two distinct node byte strings have the same digest. The exceptional inputs come from the particular walks being compared.
* `insertion_order` proves that permuting the insertions with the same metadata function gives the same tree. This is a statement about storing an already chosen collection of records. The order in which transactions execute can affect both their results and the generated metadata.

The model assumes the hash function and works on decoded nodes. It does not verify the SHA-512Half implementation, network path parser, C++ serialization and memory behavior, or database persistence. The release also uses transaction trees without metadata in other contexts. The leaf tag and payload above apply only to the transaction-plus-metadata variant.
