# Account-based deposit preauthorization

[DepositEntry.lean](proofs/DepositEntry.lean) checks a restricted DepositPreauth payload at the key used by [StoredPolicy](StoredPolicy.md). It proves when the policy's test for a key being present agrees with a successful read of a matching record. It also proves the entry stays unchanged through any successful [account replay](proofs/RootReplay.lean) starting at a canonical tree where this one lookup is well typed.

## Wire format

The [entry template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L245-L256) and [common ledger fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/LedgerFormats.cpp#L11-L34) allow more forms than this model accepts. We select a single account authorization with neither Sponsor nor LedgerIndex nor AuthorizeCredentials. Both account IDs must be nonzero, distinct and fit 160 bits. The [creation path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/DepositPreauth.cpp#L163-L201) places the owner in Account and the preauthorized party in Authorize. [Preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/DepositPreauth.cpp#L46-L81) checks for a single action, a nonzero target and no self-authorization.

The table follows [release field IDs](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L36-L347), [ascending field-code order](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STObject.cpp#L895-L946) and [length-prefixed accounts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAccount.cpp#L71-L82). Offsets count from zero. The middle column gives the bytes before each value, in hexadecimal.

| Offset | Header and length prefix | Value |
| ---: | --- | --- |
| 0 | `11` | LedgerEntryType, `00 70` |
| 3 | `22` | Flags, UInt32 |
| 8 | `25` | PreviousTxnLgrSeq, UInt32 |
| 13 | `34` | OwnerNode, UInt64 |
| 22 | `55` | PreviousTxnID, 32 bytes |
| 55 | `81 14` | Account, 20 bytes for the payment destination |
| 77 | `85 14` | Authorize, 20 bytes for the payment source |

`release_fields` and `length_encode` establish this exact 99-byte stream. `decode` reads the fixed offsets, checks bounds and requires byte-for-byte reconstruction. `decode_iff` proves success exactly on the encodings of valid rows. `injective` proves uniqueness on that domain. The codec permits every width-correct flags word, page and previous transaction reference. It leaves the history, directory and semantic validity of those fields to ledger invariants.

## Which lookup assumptions matter

The account [namespace](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L100-L103) gives the [SHA-512Half](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L130-L135) preimage `00 70` followed by the [owner and authorized account](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L387-L391), each 20 bytes. `read h t src dst` uses the supplied hash and this preimage. It checks that the decoded row names exactly the requested pair in that order. `pair_unique` shows two successful reads at one key give identical records and ordered account pairs even if the supplied hash has collisions.

* `WellTyped h t src dst` allows a missing entry. If bytes exist they must encode a valid matching row. `consistent_iff` makes this a decidable test on the tree. `wellTyped_iff` characterizes it exactly as agreement between the policy's raw presence test and typed success. `typing_independent` constructs a structurally canonical tree with an AccountRoot payload at the requested key to demonstrate why tree shape alone cannot establish this fact.
* The [release wrapper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/entries/DepositPreauthEntry.h#L19-L35) resolves a [keylet through read or peek](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/entries/SLEBase.h#L56-L66). [Ledger::read](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L475-L492) rejects a zero key. `ledgerRead` includes that guard. `ledger_agreement_iff` proves the exact extra requirement that a present record's key be nonzero. The [type and key check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Keylet.cpp#L9-L24) and [apply-view cache](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L428-L460) rely on ledger construction for payload consistency. The model explicitly checks account names and the narrower format. It does not model cache state or C++ exceptions.
* For distinct existing accounts without credentials, the [direct payment branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L836-L866) and [preauthorization helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L371-L401) need approval only if the destination is restricted and either the amount or its old balance exceeds the base reserve. `agreement_iff` proves the raw deposit rule and the executable typed decision agree exactly when this condition implies `WellTyped`. `required_ledger_iff` gives the guarded lookup version when the key is nonzero.
* `step_iff` and `required_step_iff` connect the decision to the projected pipeline under the account snapshot, packet validity, covered fee, master-key authorization, sequence, tag and codec premises from StoredPolicy. `local_outcomes` demonstrates a funded, restricted payment requiring approval gives local code 139 with the key absent and 0 in a second snapshot containing a valid matching row. `extend_snapshot` builds the latter by a single tree insertion for comparison. These snapshots hold account records fixed. Actual creation also requires reserve checks, an owner-directory update, owner-count accounting and potentially sponsorship.

## Proof paths and replay

`opening` proves the generated SHAMap path gives the same typed answer as direct traversal. `check_binding` reduces any inconsistent positive opening to a [hash exception](SHAMap.md) on the compared paths. Failure to verify a path gives no absence certificate.

`replay_frame` uses the [undo journal](RootUndo.md). Every overwritten payload was an 87-byte AccountRoot immediately before its write. A well-typed preauthorization key is either absent or contains 99 bytes, so no such write can touch it. This proves preservation of the actual lookup, well-typedness and raw approval through mixed paid and fee-only receipts without assuming globally injective keys. `replay_deposit` holds the evaluated destination row and fees fixed. Changing that balance can change the small-payment exception. The proof covers account replay only, excluding additional maintenance and DepositPreauth transactions.

## Fixture

`fixture_wire` and `fixture_decode` check a 99-byte test vector with OwnerNode `ABCDEF0123456789`, PreviousTxnLgrSeq `F1234567`, a digest consisting of bytes 0 through 31 and zero flags. The account is `rhBjfCwhG4aeDC8J5qLY1weCf94Rb8Yihk` and the authorized sender is `r8nELH3uTb2S53kGARs5C7ZTmPfmwoV5N`. A separate local comparison against `ripple-binary-codec` 2.11.1 matched the full encoded stream and decoded fields. The fixture is synthetic. Neither this comparison nor the model establishes equivalence to the compiled release or reachability of the fixture from genesis.

