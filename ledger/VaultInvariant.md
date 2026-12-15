# Vault balances, shares and settlement

[Combined proof](ProtocolView.md) · [Protocol slot 25](InvariantCoverage.md) · [Lean statements](evidence/statements.txt)

For an included success with the vault rule enforced, a live vault image in the selected journal must have a resolved share issuance. Its available balance is between zero and total assets. Under the arithmetic conditions below, a native deposit increases available assets by the sender’s fee-adjusted debit. A withdrawal with a recorded movement decreases available assets by the recipient’s fee-adjusted credit. [ProtocolVault](proofs/ProtocolVault.lean) proves these implications on the journal chosen by the retry logic.

## Following the journal

1. [VaultData](proofs/VaultData.lean) decodes the [vault and share snapshots](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L53-L90) using the same field trees and token observations as the immutable-field and public-balance checks. A vault has tag 132. The fee payer observation distinguishes sender, delegate, direct sponsor and prepaid sponsorship.
2. [VaultJournal.scanned](proofs/VaultJournal.lean) identifies the four ordered lists and the last recorded delta by key for the [entry walk](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L92-L211). A liability increase has negative sign in the share issuance delta. A touched account with zero movement can still have a record. The visit can retain the terminal fields of a deleted object for the delta, while excluding that object from the new live snapshots.
3. [VaultDelta](proofs/VaultDelta.lean) builds the asset and share lookup preimages. The [trust-line lookup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L212-L244) has the same key in both orientations. The sign depends on account order. The [share lookup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L301-L313) uses the issuance for the pseudo-account and the holder key for a user.
4. [Fee correction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L245-L299) before the 3.4 cleanup fix adjusts only the sender when it is the nominal fee payer. Otherwise a recorded zero survives. With the fix, the actual debited account gets the add-back and an economically zero native movement becomes absent. Prepaid sponsorship supplies no debited root. No non-native movement receives an XRP fee correction.
5. [InvariantVault.check_iff](proofs/InvariantVault.lean) characterizes the Boolean result, including exceptional shapes of the *data* such as several vault images. Non-success codes pass this specific check. Most success failures use the enforcement switch. In the [matched deletion branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L530-L590) the zero-supply and empty-vault result returns directly. The matched share entry is a prior image. Its presence alone does not establish removal of the issuance from the ledger.

## What acceptance requires

[VaultBalance.Sound](proofs/VaultBalance.lean) separates the [shared balance rules](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L602-L817) from transaction-specific actions. The supply cannot exceed its maximum. Zero supply implies empty total and available balances. For fixed precision it also implies zero deployed assets. The fixed-precision test uses the cached total obtained by downward addition and conversion of available and deployed assets. It constrains loss relative to deployment, requires representable nonnegative deployed principal and checks nonnegative accrual. Legacy versions bound loss by the total less available, with one unit of tolerance in the corrected non-integral branch. The nonnegative loss floor depends on the cleanup rule.

| Action | Model and result |
|---|---|
| [Create](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L851-L927) | [VaultAction.Created](proofs/VaultAction.lean) relates the pseudo-account, issuer, reverse link, initial balances and optional dates. |
| [Set](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L928-L983) | No pseudo-account asset movement, unchanged available and total balances, unchanged matched prior supply and a guarded capacity test. |
| [Delete](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L530-L600) | [ProtocolVault.removed](proofs/ProtocolVault.lean) gives exactly one prior vault, no live vault after the edit and a matching zero prior issuance under enforcement. |
| [Deposit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L984-L1148) | [VaultTrade](proofs/VaultTrade.lean) checks phase, movement, amount bound, capacity, share mint and balances. The [XRP proof](proofs/VaultFlow.lean) gives a strictly positive movement bounded by the requested amount. |
| [Withdraw](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L1149-L1388) | A paired share burn is required. With a movement, the XRP proof excludes a second adjusted sender payment when the recipient differs. Without one, prior total equals loss, available assets are unchanged and there is no fee-adjusted recipient movement. |
| [Claw back](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L1389-L1508) | Under exact native arithmetic and final balance constraints, the sender is the prior owner, the vault was empty with positive supply and the holder has a paired burn without pseudo-account movement. |
| [Originate a loan](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L321-L390) | A closed vault must be in its investment period. [LoanSchedule](proofs/LoanSchedule.lean) treats the separate loan maturity calculation. |

[VaultTotals](proofs/VaultTotals.lean) reproduces the [choice of scale and reconciliation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L391-L480) and the [delta helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/VaultInvariant.cpp#L1511-L1533). Under `Exact`, the native deposit and withdrawal equations use ordinary addition, subtraction and an identity ambient cast. Write `D` for the pseudo-account change, `E` for the corresponding user account change and `F` for the fee if paid by that account, zero otherwise.

~~~text
new available = old available + D
E + F + D = 0
new total = old total + D     when the vault does not use fixed precision
~~~

[ProtocolVault.stable](proofs/ProtocolVault.lean) uses a retained, existing, nondeleted row, the active field protection rule and V1.1 to preserve asset, pseudo-account, owner, share ID, fixed-precision status and dates across that row. This proof uses an actual shared row. Two singleton lists alone would not identify the keys.

## Time boundaries

[VaultPhase](proofs/VaultPhase.lean) uses [widened date comparisons](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/VaultHelpers.cpp#L792-L824), the [release constants](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L345-L396) and [parent close time](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L54-L68). For valid closed dates the gap is at least 180 seconds and strictly below 946,708,560 seconds. The additions fit signed 64-bit arithmetic for every 32-bit subscription date.

| Parent close time | Phase | Permitted by the phase test |
|---|---|---|
| At or before subscription deadline | Subscription | Deposit, withdraw |
| After subscription and before redemption | Investment | Originate loan |
| At or after redemption | Redemption | Withdraw |
| Open-ended vault | No phase | All three |

An absent date never expires. Closed-vault creation separately requires both dates. These tests grant no independent right to move assets.

## Compiled helpers

The [extractor](machine/vault.py) places the release date helpers, the fee-recovery body and the deletion block into a [scalar adapter](machine/vault.cpp.in). The [ELF](machine/vault.elf) contains 73 instruction words. The [six contracts](machine/check_vault.py) have 22 terminal guards in total. The [report](evidence/vault/results.json) records one `unsat` per contract and two `sat` instruction-change controls. [Generation](machine/vault_terms.py) reconstructs [the expected terms](proofs/VaultTerms.lean) from the same formulas.

| ABI symbol | What the Lean connection covers |
|---|---|
| `vault_gap` | [VaultWords.widened](proofs/VaultWords.lean) relates the word to the exact interval above. |
| `vault_expired`, `vault_phase` | Absent optional values, either endpoint convention, all 8-bit kind tags and 32-bit times. |
| `vault_present`, `vault_delta` | [VaultFeeWords.party](proofs/VaultFeeWords.lean) relates the presence bit and value-or-zero to the selected optional delta. It assumes exact fee addition and a signed 64-bit adjusted result when a record exists. |
| `vault_remove` | The prior vault and a single matching or nonmatching share candidate summarize the earlier lookup. The result agrees with the Lean deletion rule under a 16-bit transaction type and signed 64-bit prior balances. |

The fee adapter receives equality flags and uses modular unsigned addition. Its independent words distinguish a missing movement from a present zero. The time adapter represents the clock by its unsigned count. The deletion adapter uses zero comparisons on words. These contracts cover scalar projections of the code. They do not execute the full validator or prove the surrounding map lookups, allocation, class layout, exception behavior or decimal library.

## Assumptions

[VaultMath](proofs/VaultMath.lean) parameterizes Number arithmetic, casts, exponent selection and issued-asset ratio operations. IOU comparisons use common subunits of sufficient precision, with the [amount conversion](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1421-L1447) and [rate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/TokenHelpers.cpp#L564-L569) represented by typed observations. Signed token conversions, chronology, field decoding, key hashes, rule snapshots and helper reads must correspond to the release. Arithmetic hooks must return normally, including C++ evaluations that a Boolean expression can skip in Lean. Assertions must hold or be disabled. No claim is made here about transaction authorization, exact share pricing, arbitrary decimal precision, database writes or the full consensus path.
