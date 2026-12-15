# Concrete transaction and state digests

[DigestBridge.lean](proofs/DigestBridge.lean) connects [SHA-512Half](SHAHalf.md) to the [SHAMap](SHAMap.md) and [transaction map](TxMap.md) models. The executable entry points use `XRPL.DigestBridge`. The original transaction-ID, framing and leaf-tag functions are already computable, so [the definitions](proofs/DigestBridge.lean#L9-L25) specialize them directly.

| Function | Meaning |
|---|---|
| `id r`, `idBytes r` | Transaction key as an indexed digest or as 32 bytes |
| `payload r meta` | The canonical signed packet and supplied metadata, each with its own variable-length prefix |
| `txHash` | SHA-512Half after the transaction-tree leaf tag substitution |
| `accountKeyBytes a` | First 32 digest bytes of the AccountRoot key input |
| `stateRootBytes t`, `txRootBytes t` | State or transaction-plus-metadata root as a 32-byte list |

[The byte-list evaluators](proofs/DigestBridge.lean#L240-L333) materialize child digests before concatenation. This avoids recalculating each child hash for each requested byte. The proof of `root_bytes_correct` uses structural induction over the entire tree, including empty branches. It gives equality to the indexed root under the corresponding hash function. `restore_state` and `restore_tx` prove that converting these lists back to indexed digests returns the original model's roots.

## What the digests cover

Let W be the [encoded packet](PaymentPacket.md), M the supplied metadata and VL the length prefix of the following byte string. The [release tag constants](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/HashPrefix.h#L20-L54) are four bytes ending in zero. The rows below list bytes from left to right.

| Value | Input | Release mapping |
|---|---|---|
| Transaction ID | `TXN\0`, W | [STTx](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L81-L97) and [STObject::getHash](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L372-L379) |
| Stored payload | VL(W), W, VL(M), M | [Ledger::rawTxInsert](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L597-L611) |
| Transaction leaf | `SND\0`, payload, transaction ID | [Transaction-plus-metadata leaf](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/SHAMapTxPlusMetaLeafNode.h#L51-L71) |
| Account leaf | `MLN\0`, serialized entry, AccountRoot key | [Account-state leaf](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/SHAMapAccountStateLeafNode.h#L51-L71) |
| Nonempty inner node | `MIN\0`, 16 child digests in branch order | [Inner node](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapInnerNode.cpp#L196-L209) |

[Length and layout proofs](proofs/DigestBridge.lean#L65-L162) cover valid signed packets and metadata up to 918,744 bytes. The transaction-ID input adds four bytes to W. A fee-only outcome for the same packet has the same ID. The payload adds two to six bytes to the combined packet and metadata lengths, giving a conservative maximum of 1,837,494 bytes. Each leaf input adds 36 bytes to its stored data. Each inner input has 516 bytes. An empty branch uses 32 zero bytes directly. A release inner node with no occupied branch must be represented as an empty tree. The model's explicit inner constructor always hashes the 16 digest slots.

## What equal digests imply

[HalfCollision](proofs/DigestBridge.lean#L28-L41) means two distinct inputs have equal first 32 bytes of the computed 64-byte SHA-512 results. The remaining 32 bytes may differ. No global injectivity or collision-resistance assumption is introduced.

- Different nonzero 160-bit AccountIDs sharing an AccountRoot key give a collision on the 22-byte key inputs. [Equal account-leaf digests for those accounts](proofs/DigestBridge.lean#L54-L63) imply either a key-input collision or a collision on the encoded leaves.
- Equal transaction IDs for distinct valid packets give a collision on their prefixed signed encodings. Equal payloads imply equal packets and equal metadata by unique length decoding. If either the packet or metadata differs, [equal transaction-leaf digests](proofs/DigestBridge.lean#L139-L149) imply a collision on the leaf encodings.
- [The state and transaction binding results](proofs/DigestBridge.lean#L164-L237) locate discrepancies on the relevant tree walks or decoded membership path. The exceptional cases are a collision on different nonempty node encodings or a nonempty node hashing to the distinguished zero digest. The latter can occur in the model without a second hash input. Equality of roots with distinct whole states requires canonical trees for the whole-state theorem. The transaction root theorem requires two successful modeled builds and recovers a matching packet and metadata in the second collection unless an exceptional case occurs.

The proofs model byte commitments. Storage, path decoding, packet authorization, the meaning of supplied metadata, and the correspondence between release execution and model inputs are separate obligations.

## Evaluation checks

The [dummy signed-packet fixture](proofs/PaymentPacket.lean#L263-L274) has 171 bytes and ID `0e82adcf437688417108bfede8a459f0dfbc0498d12391591a2cbcdf03117dd9`. Lean evaluation matched independent Python framing and SHA-512 calculations for that ID and eight transaction leaves. The metadata used repeated byte `5a` at lengths 0, 1, 151, 192, 193, 291, 12,480 and 12,481. These lengths exercise both variable-length header transitions. Synthetic state and transaction trees with a single leaf at depths 0, 1, 2 and 6 also matched. These examples test hashing and framing only. The fixture has a dummy key and signature.
