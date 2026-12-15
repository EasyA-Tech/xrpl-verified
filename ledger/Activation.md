# Amendment snapshots and transaction gates

[Activation.lean](proofs/Activation.lean) interprets the declared transaction-type gate under an arbitrary rules snapshot. [AmendmentTable.lean](proofs/AmendmentTable.lean) covers all **86 transaction types and 113 registered amendments** in the pinned 3.5.0 source. The proofs classify 58 gated types, 25 ordinary types with no declared gate and 3 system types. They make no assertion about the currently enabled amendments on any network.

## What enables a gate

[Ledger rule construction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ReadView.cpp#L61-L80) uses the `sfAmendments` vector when the amendments entry has both a digest and a readable record. Otherwise only presets contribute. [`Rules::Impl::enabled`](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Rules.cpp#L111-L145) accepts IDs in either the presets or the loaded ledger set. [`loaded`](proofs/Activation.lean#L52-L59) proves the exact membership test, allowing repetitions and arbitrary input order.

Support, retirement and default voting behavior are separate [registration metadata](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Feature.cpp#L375-L386). The release includes [known but unsupported amendments](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/features.macro#L18-L35). In this snapshot model an ID can be present regardless of support, and support alone cannot put it in a snapshot. [Two kernel-checked examples](proofs/Activation.lean#L208-L216) illustrate this distinction using hypothetical inputs. They do not establish that a server would continue processing a ledger containing an unsupported amendment.

[Transaction settings](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxSettings.h#L72-L88) default to a zero amendment ID. [Permission table construction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Permissions.cpp#L50-L58) stores each type's declared ID. [`getTxFeature`](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Permissions.cpp#L212-L224) interprets zero as absence of a gate. [The Lean lookup](proofs/Activation.lean#L73-L135) distinguishes an unregistered type from a registered type with no declared gate. It proves agreement of the lookup domain with [FormatCheck](proofs/FormatCheck.lean) and existence of a nonretired, nonzero, 256-bit ID for every declared target.

[`activation_witness`](proofs/Activation.lean#L170-L199) proves that, for a blocked declaration, adding a single ID opens its type gate exactly when the added ID is its own target. Extending the active set preserves all open type gates. Later checks can impose additional restrictions. [`history_gate`](proofs/Activation.lean#L200-L206) links this result to [the one-amendment model](proofs/Amendments.lean#L274-L282) under an explicit assumption that its final phase matches inclusion in the supplied ledger vector for that ID. A preset can independently enable the gate. No vote-to-ledger inclusion theorem is assumed for a live network.

## Release map

The table groups the [generated transaction rows](proofs/AmendmentTable.lean#L252-L339) by their [release declaration](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L45-L1238). Numbers are decimal transaction type codes. Ranges are inclusive.

| Type codes | Declared gate or handling |
|---|---|
| 0–5, 7–8, 10, 12–21, 25–30 | Ordinary, no declared gate |
| 31 | `featureAMMClawback` |
| 35–40 | `featureAMM` |
| 41–48 | `featureXChainBridge` |
| 49–50 | `featureDID` |
| 51–52 | `featurePriceOracle` |
| 53 | `fixNFTokenPageLinks` |
| 54–57 | `featureMPTokensV1` |
| 58–60 | `featureCredentials` |
| 61 | `featureDynamicNFT` |
| 62–63 | `featurePermissionedDomains` |
| 64 | `featurePermissionDelegationV1_1` |
| 65–70 | `featureSingleAssetVault` |
| 71 | `featureBatchV1_1` |
| 74–78, 80–82, 84 | `featureLendingProtocol` |
| 85–89 | `featureConfidentialTransfer` |
| 90–91 | `featureSponsor` |
| 92–93 | `featureConfidentialMPTKeyRotation` |
| 94–95 | `featureCosign` |
| 100–102 | System transactions handled by `Change` |

The [transaction switch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L75-L95) selects the concrete transactor. In [ordinary preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/Transactor.h#L699-L726), a disabled declared feature takes priority over `T::checkExtraFeatures`. Both failures return `temDISABLED`. The model distinguishes them as `.typeDisabled` and `.extraDisabled`. [`dispatch_proceed`](proofs/Activation.lean#L144-L169) means only that these two tests passed. The extra-feature result is a parameter except for the Payment specialization below. For example, [PermissionedDomainSet](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/permissioned_domain/PermissionedDomainSet.cpp#L26-L30) also requires credentials, while [AMMCreate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/dex/AMMCreate.cpp#L39-L50) performs further feature and asset tests.

[Three type aliases](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/transactors/system/Change.h#L66-L68) use the [specialized Change preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/system/Change.cpp#L34-L75). They produce `.system`. [`system_mask`](proofs/Activation.lean#L259-L270) derives the initial flag mask of `0x3ffcffff` when LendingProtocol is enabled and zero otherwise. The specialized account, fee, signature, sequence and later ledger checks remain outside this interpreter.

## Direct XRP Payments

[Payment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L49-L61) has no declared type gate. Its [additional feature check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L86-L95) requires Credentials for a present `CredentialIDs` field and PermissionedDEX for a present `DomainID` field. [`payment_fields_iff`](proofs/Activation.lean#L218-L243) uses their packed codes [1245189](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L379) and [327714](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L216).

For the following flag results, assume a direct native-to-native Payment, a consistent rules snapshot, decoded fields with unique codes and no `SendMax` or `Paths`. The caller supplies parent-batch and destination-existence observations. [`flagsOf`](proofs/Activation.lean#L364-L378) reads [`sfFlags`](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L51) as an unsigned 32-bit value and defaults it to zero, following [`getFlags`](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L508-L523). The field identity must represent that numeric value.

- The [universal bits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L40-L46), [Payment bits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L103-L108) and [mask formula](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L265-L277) give `0x3ff0ffff` as the native Payment rejection mask. [`Payment::getFlagsMask`](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L97-L111) separately selects `0x3ffdffff` for an MPT destination without MPTokensV2. The [generic mask test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L100-L115) rejects any nonzero intersection.
- [`direct_iff`](proofs/Activation.lean#L302-L316) derives that the [three routing flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L231-L251) must be absent. The [inner-batch bit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L335-L344) must match parent presence and requires BatchV1_1 when set. The [account-creation sponsorship bit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L126-L139) requires Sponsor and [fails preclaim for an existing destination](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L444-L450).
- [`standalone_existing`](proofs/Activation.lean#L317-L325) proves across all 32-bit values that only **0** and **0x80000000** pass these flag checks for a standalone Payment to an existing account. [`minimal`](proofs/Activation.lean#L381-L396) verifies the type, additional feature and projected flag tests for the eight field codes used by [LocalPayment](proofs/LocalPayment.lean#L17-L28), for every rules snapshot.

The flag results describe the conjunction of selected tests, without promising a particular first failure or successful payment. They omit delegation, sponsor fields, network identity, signature and fee checks, balances, authorization, credential validation, domain validity and other transaction behavior.

## Reproduction and trust boundary

Regenerate the table from the project root with `python3 tools/amendment_table.py evidence/catalog.json proofs/AmendmentTable.lean`. The [generator](tools/amendment_table.py) checks amendment IDs using the first 32 bytes of SHA-512 over each ASCII registration name, following [registration](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Feature.cpp#L237-L252) and [symbol construction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Feature.cpp#L435-L451). It cross-checks catalog gate symbols against the settings text. The [kernel checks](proofs/AmendmentTable.lean#L341-L370) cover exact key lists, uniqueness, ranges, counts and gate references. Catalog extraction and correspondence with C++ are trusted source mappings.

An independent executable comparison with the Lean SHA implementation matched all 113 names. This is a finite runtime check. After building the modules, the following Lean snippet reproduces it.

```lean
import AmendmentTable
import SHAHalf
open XRPL XRPL.AmendmentTable

def agrees (a : Entry) : Bool :=
  let raw : SHAMap.Blob :=
    a.name.toList.map (fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩)
  ((SHAHalf.full raw).take 32).foldl (fun n b => n * 256 + b.val) 0 == a.id

#guard entries.all agrees
```

