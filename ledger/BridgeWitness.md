# Bridge witness messages, admission and quorum

[BridgeSource.paid_iff](proofs/BridgeSource.lean) follows an ordinary, parsed XRP attestation from the witness message to a payment recorded by the automatic claim model. For that model, the returned payment exists exactly when the signature and amount checks pass, the door and signer authorize the vote, the stored claim matches, the updated votes meet quorum for the same destination, and the native finalizer succeeds. A successful transaction result alone can also mean that a vote was retained for later use.

## What the witness signs

[BridgeMessage](proofs/BridgeMessage.lean) constructs the fields that [the ordinary claim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XChainAttestations.cpp#L188-L225) and [account-creation claim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XChainAttestations.cpp#L324-L369) send to the verifier. The [transaction conversion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L1163-L1185) substitutes OtherChainSource for the transaction sender before reading the attestation. The release converts the [direction field](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XChainAttestations.cpp#L75-L90) to a Boolean. The theorem concerns this parsed value.

| Field in serialization order | Ordinary claim | Account creation |
|---|---|---|
| 64-bit identifier | XChainClaimID | XChainAccountCreateCount |
| Amount | Sending amount | Sending amount |
| SignatureReward | Omitted | Reward amount |
| Destination | Optional | Required |
| OtherChainSource | Source account | Source account |
| AttestationRewardAccount | Reward recipient | Reward recipient |
| WasLockingChainSend | 0 or 1 | 0 or 1 |
| XChainBridge | Both doors and issues | Both doors and issues |
| Bytes with both doors populated and native XRP | 153 without destination, 175 with destination | 185 |

The signed statement is the serialized field list. The public key, signer account, signature and outer transaction sender have separate roles. Signature validation checks a key against the message. The signer's authority comes from ledger state. No theorem infers authority from the signed message alone.

- `ordered` and `serialized` prove strict field order and equality with the [all-fields serializer model](proofs/SignedFields.lean) for any field-default and value projections. The model follows [the object serializer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L896-L948), [type codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L45-L75) and [field indices](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro).
- `layout` specifies each field header and body. It uses [native amount serialization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L737-L761) and [variable-length accounts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAccount.cpp#L72-L82). The [bridge serializer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STXChainBridge.cpp#L122-L128) writes the locking door, locking issue, issuing door and issuing issue in order. Each [native issue](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STIssue.cpp#L96-L104) supplies 20 zero currency bytes.
- `prefix_free` proves that equality of two well-formed message byte streams with arbitrary trailing bytes forces both the messages and the trailing bytes to agree. `wire_bytes` bounds every emitted byte. `BridgeSource.binding` specializes equality to ordinary claims with populated doors, canonical XRP issues and representable fields.
- [BridgeSignature](proofs/BridgeSignature.lean) connects the serialized bytes to the [release signature dispatch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L258-L328). Ed25519 receives the message and the key without its first byte. For secp256k1 the model uses SHA-512Half of the message and the [default full-canonicality condition](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PublicKey.h#L245-L249). `digest_bound` gives either equality of the underlying messages or an explicit collision of the truncated hashes. The elliptic-curve checks and account derivation remain external functions.

## What the ledger checks

[BridgeAttest](proofs/BridgeAttest.lean) characterizes the [common attestation checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L1187-L1304) including key shape, the amendment-dependent weak-key test, conversion, verification, amount legality and source issue. `malformed`, `bad_proof` and `preflight_iff` distinguish result codes −299, −259 and 0. [BridgeSignature.check_iff](proofs/BridgeSignature.lean) derives the preflight facts for both native forms from parsed fields and the signature primitives. The [network amount limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L616-L619) applies to the native magnitude. The specific preflight routine tests positivity of the sending amount.

[BridgeSigners](proofs/BridgeSigners.lean) models [reading the door, quorum and weight map](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L755-L790) from decoded ledger entries. Missing door accounts and [failed entry extraction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/SignerEntries.cpp#L22-L52) return 144. A missing signer list at a present door returns 178. The weight map uses the last assignment for a repeated account. The extraction theorem bounds each weight by the 16-bit field width. A [valid signer policy](proofs/SignerPolicy.lean) additionally gives distinct signers, positive weights, a reachable positive threshold and at most 32 entries. These additional conditions are explicit premises.

[BridgeWitness](proofs/BridgeWitness.lean) covers the [authorization branches](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L110-L176). A listed signer without an AccountRoot can use its master key. An existing account can use its enabled master or its registered regular key. The code denoting an unlisted signer is 139. The code for an incompatible account and public key is 185.

## Counting votes and paying rewards

The [update loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L280-L335) replaces the first vote of the same signer in its original position or appends a new signer. A permitted repeat sets `changed` even when the vote bytes are unchanged. `replace` characterizes exactly which other votes survive under an initial uniqueness premise. The [quorum helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L189-L239) removes votes that have lost authority and selects matching fields. The [ordinary matcher](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XChainAttestations.cpp#L500-L507) checks amount and direction. The [creation matcher](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XChainAttestations.cpp#L590-L598) also compares the reward amount.

An automatic claim requires an exact destination match. The [explicit owner claim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L340-L353) ignores the recorded destination. `auto_manual` shows that, on the same snapshot and before claim deletion, a successful automatic quorum for ordinary votes also meets the owner's threshold. Its reward list occurs in order inside the owner's reward list. Reward destinations can repeat. `reward_position` and `reward_count` preserve both order and multiplicity.

`tally32_eq` connects repeated 32-bit additions with one final modular reduction. The [stored-array constructor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XChainAttestations.cpp#L682-L691) checks a [256-vote limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/XChainAttestations.h#L360). Even 257 entries after a single insertion, each with a 16-bit weight, fit the accumulator. `BridgeSigners.retained_limit` tightens this to at most 32 retained votes given a valid current policy and uniqueness of stored signer identities.

For two eligible quorums under the **same valid policy**, `shared_quorum` gives the inequality

~~~text
2 × quorum ≤ total signer weight + weight of common signers
~~~

If twice the threshold exceeds the total weight plus the weight of a designated set of signers, `shared_signer` finds a common signer outside that set. The proof assumes distinct signer identities within each collection. It establishes no honesty, independence of keys, finality of the remote chain or correctness of witnessed events.

## Replay and scope

[BridgeExport.lean](tools/codec/BridgeExport.lean) emits [twelve buffers](evidence/bridge-bytes.txt) from six synthetic messages in both directions and their six digests. [The optional Node comparison](tools/codec/bridge.cjs) encodes and decodes the fields using ripple-binary-codec, then computes each digest with Node's SHA-512 implementation. Run `node bridge.cjs "$evidence"` in the offline scratch directory described in [the fixture instructions](Implementation.md#independent-fixture-comparison). These checks use synthetic IDs and no signatures.

The byte proofs cover native XRP on both sides with parsed fields. The more general vote-selection proof uses projected asset and amount equality. Mapping issued assets, the complete transaction decoder, signer-list storage, cryptographic libraries, and production C++ execution to these definitions remains open. A successful payment in `BridgeSource.applied` binds the incoming vote to its source claim, amount, door, reward and authorization. Historical votes need separate provenance evidence.
