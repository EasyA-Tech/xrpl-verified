# Signed XRP Payment examples

[PayFixture.lean](tools/codec/PayFixture.lean) runs the one-transaction model on two public [RootVector packets](proofs/RootVector.lean). Each packet authorizes a 12-drop fee. The first sends 1,000,000 drops from a 4,000,000-drop account to a 2,000,000-drop account. The second sends 50,000 drops in the next child ledger. All balances and supply figures below are drops.

| Case | Destination sequence | Result | Sender | Recipient | Child supply | Metadata bytes |
|---|---:|---|---:|---:|---:|---:|
| All catalog amendment IDs enabled | 3 | 0, paid | 2,999,988 | 3,000,000 | 5,999,988 | 291 |
| Empty rule lists | 0 | 0, paid | 2,999,988 | 3,000,000 | 5,999,988 | 291 |
| SingleAssetVault in ledger rules | 0 | 147, fee only | 3,999,988 | 2,000,000 | 5,999,988 | 151 |
| Second packet after first row | 3 | 0, paid | 2,949,976 | 3,050,000 | 5,999,976 | 286 |

The four rows run [PayExecute.build](proofs/PayExecute.lean) and independently inspect the initial and retained protocol votes. In the fee-only row the sole false first-pass finalizer is `ValidPseudoAccounts`. Every retained protocol vote is true. Each row checks receipt bytes and charge, full versus protocol-only scope, both serialized accounts including threading, the decoded metadata envelope at index zero, affected-node bytes derived from expected rows, transaction leaf framing, supply, header linkage and both roots. The second packet reuses the first child's header and decoded accounts, rebuilding the two-leaf tree and checking its parent root before running.

A fifth case runs [PayClose.close](proofs/PayClose.lean) with SingleAssetVault in the presets and a synthetic recent history of 98 digests. The fee-only result and account bytes match the third row. The transaction root stays the same and the state root changes. The [recent history write](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L940-L968) appends the parent hash and records ledger 99.

Ten negative cases return `none` at both the restricted admission function and the builder. They cover a trailing byte, a signature from the other packet, a future sequence, replays after payment and after reset, insufficient reserve, insufficient recorded supply, disabled master, missing destination tag and missing deposit preauthorization. These are exclusions from this builder's input profile. They do not predict the full node's return codes or fee policies for excluded transactions.

## What the fixture establishes

The addresses and signatures come from [the offline interoperability test](tools/codec/account.cjs), which checks Ed25519 signatures with Node's crypto implementation. The Lean gate accepts exactly the two public key, signature and signing-message triples and supplies the expected account for the known key. It provides no general signature verification or account derivation proof. Known-answer checks use the first paid state root, transaction root and header hash and the charged transaction root in [account-decoded.json](evidence/account-decoded.json). The charged reference uses a different destination sequence. Only the source contributes to that transaction's metadata, so the transaction root is comparable. This test shares Lean serialization routines with the model.

[PayCache.lean](proofs/PayCache.lean) proves a separate universal result. Materializing the [account keys](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L234-L238) for any two addresses as byte lists preserves the full index function, including all other inputs and equal cached addresses. `index_eq` and `real` use `DigestBridge.restore`. `same` preserves the entire cryptographic configuration whenever the original index function was `SHAHalf.accountKey`. `build_iff` applies `PayClose.build_iff` under canonical-tree and matching parent-root hypotheses. This removes repeated hash evaluation by the interpreter. The execution examples do not discharge global tree or history disjointness assumptions by kernel proof.

The zero-sequence ordinary destination intentionally exercises [pseudo-account detection and enforcement](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1127-L1213). It has none of the pseudo-account fields. The disabled case follows the normal return path and assumes the source assertion at lines 1195–1198 does not terminate execution. The enforced case uses the [full check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1779) and [protocol-only retry](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1484-L1500). A retry discards the [destination balance and flag changes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L860-L875). These rule sets, balances, historical digests and account combinations are synthetic. The examples make no claim of network reachability.

## Replay

After compiling the proof modules with Lean 4.19.0, set `LEAN_PATH` to the absolute directory containing their `.olean` files. From the package root run

```sh
lean --trust=0 -DwarningAsError=true tools/codec/PayFixture.lean
```

The expected single line is `PASS PayExecute 3 paid 1 fee-only 1 history fee-only 10 rejected`. The fixture uses `#eval` outside the proof modules.
