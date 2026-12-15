# Proposed and recorded transaction trees

The [proposed set](proofs/BookSet.lean) holds signed payment bytes. The [recorded tree](proofs/BookTx.lean) holds each committed packet together with its result metadata. The [reader](proofs/BookRead.lean) recovers the packet and its metadata in transaction-index order. All three modules use the same typed SHAMap and the executable SHA-512Half implementation.

## Correspondence with rippled 3.5.0

| Item | Preimage or rule | Source |
|---|---|---|
| Candidate transaction | Hash `TXN` plus a zero byte and the signed packet. This is both the key and the leaf digest. | [Key calculation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapTreeNode.cpp#L29-L44), [leaf](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/SHAMapTxLeafNode.h#L50-L68) |
| Recorded transaction | Frame packet and metadata separately with canonical variable-length prefixes. Hash `SND` plus a zero byte, the framed pair, then its 32-byte key. | [Ledger insertion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L598-L611), [leaf](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/shamap/SHAMapTxPlusMetaLeafNode.h#L51-L71) |
| Populated branch | Hash `MIN` plus a zero byte and the sixteen child digests in branch order. Empty slots have zero digest. | [Hash domains](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/HashPrefix.h#L36-L56), [inner hash](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/shamap/SHAMapInnerNode.cpp#L197-L209) |
| Recorded index | Use the count at insertion, encode as UInt32, and reject oversized metadata. | [ApplyStateTable](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L261-L270), [TxMeta](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/TxMeta.cpp#L233-L264) |

### Proposed set

`BookSet.exists_iff` characterizes successful insertion by distinct transaction IDs. `permutation` proves exact equality of the optional tree for every permutation, including duplicate failures. `build_iff` assumes the input packets satisfy the restricted [canonical grammar](PaymentPacket.md). It recovers canonical tree structure and exact present and absent lookups. `bound` shows that every stored key equals the digest computed from its stored bytes. `contents` opens a generated membership path.

`salt_bytes` and `salt_eq` relate the executable byte calculation to the SHAMap root. `salt_empty` gives a zero empty root, and `single_salt` explicitly hashes a one-child inner root. [Consensus uses the proposed map hash as a sorting salt](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/consensus/RCLConsensus.cpp#L498-L510). This module supplies the salt without deciding which proposals reach consensus. A transaction leaf omits the key from its hash input. `bound` depends on successful construction, and generated-path completeness makes no claim that a generic verifier independently checks the key-payload relationship in arbitrary untrusted nodes.

### Committed marks

`BookTx.Valid` requires at most 2³² marks, a valid signed packet grammar for each, and `Record.Good`. The last condition pairs a paid receipt with code 0 or a charged receipt with 104, 139, 145 or 147, with at most 918,733 affected-node bytes. The eleven-byte envelope brings the maximum to 918,744. A valid grammar makes no assertion about signature verification.

Under just these input requirements, `build_iff` is necessary and sufficient for `Certified` at the specific returned tree. The certificate includes `TxMap.Built`, unique wires, `Indexed.Order`, `Ordered.Faithful` and a per-position `Entry`. This proves the recorded ordinal, exact label, decoded envelope, framed leaf, actual lookup and generated path. `header` substitutes the header's transaction root. `payment_header` gives the stronger payment-specific result at any recorded position. It links the label to the [callback-derived changes](proofs/PayFootprint.lean), the selected candidate, and the measured request. The full result uses at most 291 metadata bytes and the fee-only result at most 151.

Successful construction itself establishes distinct IDs and wire bytes. `failure_iff_duplicate` characterizes failure by two different positions with equal transaction IDs, even when the marks are identical. On already wire-unique input `collision_iff` characterizes failure by a concrete pair of distinct transaction-ID preimages with equal SHA-512Half outputs. No blanket collision-resistance assumption enters these equivalences. The model uses `none` for duplicate insertion where the release's closed-ledger insertion calls `logicError`.

### Reading order

`BookRead.decode_iff` proves both directions for the two framed values, exact packet grammar and metadata envelope, including the length limits and exhaustion of the input. It leaves the affected-node body opaque and accepts byte-sized codes syntactically. The certificate imposes the narrower allowed result codes. `read_iff` characterizes every successful read by a mark at exactly the decoded index. `read_proof` applies the decoder to the generated proof result.

`order_exact` takes a permutation of all committed keys. Looking up each payload and selecting by ordinal yields every visible record in the original order. This captures the index-based ordering in [ledger replay](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/LedgerReplay.cpp#L13-L28). The theorem assumes the key enumeration is complete. Its visible records contain the packet, index, code and affected-node bytes. A charged receipt's actual fee need not be recoverable from the signed fee field alone.

## Two payments in one child

[BookExport.lean](tools/codec/BookExport.lean) builds a proposed set for the two public [RootVector](proofs/RootVector.lean) payments. It reads their bytes and passes them in source-sequence order to `BookBuild.build`, then recovers their order using reversed transaction keys. The parent is synthetic height 255, with 254 synthetic historical digests, a drops-format fee schedule, and two existing accounts. Both payments are included in child 256. They transfer 1,000,000 and 50,000 drops and burn 12 drops apiece. The final balances are 2,949,976 and 3,050,000. The recent history appends one parent hash.

[book.cjs](tools/codec/book.cjs) verifies the public Ed25519 tuples from [account-decoded.json](evidence/account-decoded.json) using Node crypto and `ripple-binary-codec` 2.11.1. It independently constructs both metadata bodies, both transaction leaves, the account updates, history row, roots and child header. It compares all 19 exported [buffers](evidence/book-bytes.txt). The Lean fixture uses an explicit two-tuple signature predicate. The JS implementation and successful finite comparison are external evidence, with no claim of cryptographic correctness or reachability of the starting state.

| Digest in this fixture | SHA-512Half in hexadecimal |
|---|---|
| Proposed set salt | `649EAC7D5AF41928E6AC83EA30B59731F3A6912DDA4BA93BD4A2B653D8D14954` |
| Child transaction root | `E308C7E9B4F327469347132BED392A0E7B09A1FBD07FAE3A84AB41449D561878` |
| Child state root | `0F0B9F08E37BE288DBA9ACD82C455D36C20A915566361E1B59819F5D17842456` |
| Child header hash | `39EAD360E01C9B8AA4EA9468ACED585384D4D010F9DBF944AF602F1DA6657832` |

To replay from the package root, compile the proof modules with Lean 4.19.0 and set `LEAN_PATH` to the absolute build directory. Use the package's locked codec dependencies and a scratch directory.

```sh
lean --trust=0 -DwarningAsError=true tools/codec/BookExport.lean > "$scratch/book-bytes.txt"
cmp "$scratch/book-bytes.txt" evidence/book-bytes.txt
cp evidence/account-decoded.json "$scratch/"
node tools/codec/book.cjs "$scratch"
```

## First-pass application and retained fees

[BookPass](proofs/BookPass.lean) connects the ordered, admitted payments to the [ledger builder's pass loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/BuildLedger.cpp#L119-L195). Given a canonical starting tree and a successful `BookOrdered.build`, `ordered` identifies the proposed set, execution trace, transaction map and final closure. Assuming no proposed ID is already present, `Ordering.run` returns the exact provisional state and receipt sequence used by that closure. The change count equals the input length, and the failure log and waiting list are empty. The result includes an empty proposal. The more general `pass` theorem allows an initial log, preceding marks and an arbitrary prior-ID test that misses the scheduled items.

The first pass sets `TapRetry`. [applyTransaction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/apply.cpp#L266-L317) counts an applied result as a scheduler success. The initial local payment result in this family is `tesSUCCESS` with two affected entries. The [early fee-claim gate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1717-L1762) therefore passes before the full invariant checks. If those checks produce `tecINVARIANT_FAILED`, the [fee-only reset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1484-L1500) runs protocol checks again within that same application. [The remaining commit path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1834) can retain this fee with result 147. `measured` and `applied` re-evaluate the modeled request with either retry flag. `post_eq` proves equality with the original posting operation, and `retained` proves each mark records either a payment with code 0 or a claim of the packet fee with code 147.

The trace premise requires every packet to qualify at its first scheduled position in the evolving state. The unused branch of `step` is universally quantified, so the proof does not decide what happens to rejected, deferred or exceptional inputs. It gives no guarantee about an initial local `tec`, mixed retry passes, existing IDs or inner transactions of `ttBATCH`. Lean counts with natural numbers. Matching C++ counts additionally requires a representable signed `int` pass count of changes and a representable `size_t` aggregate. On a 32-bit `int` implementation, the first-pass batch size must be at most 2,147,483,647 for this comparison, independently of the transaction index width.

