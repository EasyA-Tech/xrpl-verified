# Three LedgerHashes replay examples

[SkipFixture.lean](tools/codec/SkipFixture.lean) exercises [ValidatedClose.check](Validation.md) with the [signature-format configuration](proofs/SignedClose.lean) on three independent synthetic parent ledgers. Each begins with the two stored AccountRoot rows from [RootVector](proofs/RootVector.lean). The fixture adds existing LedgerHashes records with [TreeInsert](proofs/TreeInsert.lean), computes the parent state root, passes the bytes of the first signed payment to the [builder](PaymentResult.md) and builds a child. The builder retrieves the required rolling and page entries from the tree. The fixture uses the public test tuple for verification, XRPFees and three cleanup rules on the primary run, and inherited reserves of 1,000,000 drops plus 200,000 per owner. Each case pays 1,000,000 drops and burns 12, leaving 2,999,988 and 3,000,000 drops in the two accounts and 5,999,988 in the child header.

| Parent → child | Recent hashes before → after | Historical page | Evidence lines |
|---|---|---|---|
| 99 → 100 | 98 → 99 | Absent throughout | 1–16 |
| 256 → 257 | 255 → 256 | Creates a one-hash page for parent 256 | 17–33 |
| 257 → 258 | 256 → 256 | Preserves the existing one-hash page while the oldest recent hash is evicted | 34–51 |

For a parent at height `n`, earlier hashes are the big-endian 32-byte encodings of 1 through `n−1`. Each parent uses the last of these as its parent link, a zero transaction root, prior time 990 and close time 1000. The child links to the computed hash of this parent and closes at 1010. The parent at height 257 uses an artificial hash for 256, so these three examples do not form a single historical chain.

## Checks

- For each height, the primary run uses network 0 with fixCleanup3_2_0, fixCleanup3_4_0 and fixCleanup3_5_0 enabled. A network 1,024 run with only XRPFees must yield the same state and transaction roots. A network 1,025 run must reject the packet without NetworkID.
- Lean also runs [LedgerPayment.build](proofs/LedgerPayment.lean) without the skip edits on the same parent. The account rows, metadata, transaction payload and transaction root must agree with the maintenance run. The two state roots must differ.
- Four negative checks at the [SkipClose](SkipClose.md) layer supply an incorrect previous recent sequence in each case and a spurious existing page when parent 256 should create one. Each such build must return failure.
- Additional tests check legacy, drops and blank [fee records](FeeSettings.md), an excessive reserve, disabled XRPFees, master-key and destination-tag restrictions, a restricted receiver with missing, wrong, malformed and valid [preauthorization](DepositEntry.md), a changed signer, changed signature, wrong state digest, sequence mismatch and missing or malformed history. In the allowed comparison state, the payment preserves the preauthorization bytes. These artificial record combinations test individual predicates. They need not be reachable ledgers.
- [skip.cjs](tools/codec/skip.cjs) independently derives the account keys and skip keys, verifies the Ed25519 signature with Node crypto, serializes and decodes records using `ripple-binary-codec` and computes the SHAMap roots, headers and SHA-512Half hashes. It compares every full buffer with the [Lean export](evidence/skip-bytes.txt), including all bytes of the 8,210-byte full recent rows.

Each evidence line holds one uppercase hexadecimal buffer. Within a case the order is recent key, page key, old recent row, old page if present, parent state root, parent header preimage and digest, both new account rows, metadata, transaction payload, new recent row, new page if present, control state root, child state root, transaction root, child header preimage and digest. To recheck the supplied export after installing the locked codec dependencies, run `node tools/codec/skip.cjs evidence` from the package root.

## Scope

The release [invokes the skip update before acceptance](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/BuildLedger.cpp#L69-L98). The fixture follows the [historical and recent update branches](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L899-L969), [index formulas](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L247-L259) and [LedgerHashes schema](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L203-L207). This is an offline implementation comparison using signed packet bytes and artificial history. It does not establish the authenticity of previous ledger hashes, universal correctness of the crypto libraries, transaction admission or conformance of the full compiled server.
