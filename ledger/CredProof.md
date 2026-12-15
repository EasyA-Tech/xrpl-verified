# Credential histories and access to permissioned domains

[`CredProof.combined`](proofs/CredProof.lean) starts with empty credential and domain maps. It processes any finite interleaving of the five modeled transaction types, writes changed records to one account-state SHAMap and reads them back using proof paths. It equates the two individual access results to the typed history. **The pair check succeeds exactly when the history explains access for both accounts.**

[Credential operations](CredActions.md) · [Permissioned domains](CredDomain.md) · [Record formats](CredRecord.md) · [C++ comparison](CredNative.md) · [Example](proofs/CredScenario.lean)

## What counts as an explanation

A domain must exist. Its latest retained set must have come from the owner and the required credentials must match the submitted list up to sorting. The proof identifies the actual event and rules out any later retained change at that domain ID.

The owner qualifies directly. Every other account must have at least one accepted, unexpired credential matching both the issuer and type of a current requirement. [`CredGrant.exact`](proofs/CredGrant.lean) proves both directions and explains where that credential came from.

- For a self-issued credential, creation already records acceptance.
- For a credential from another issuer, the two most recent writes to this credential are issuance by the issuer and acceptance by the subject, in that chronological order. Both record the correct type and neither is past expiration at its respective close time. Failed and discarded attempts make no entry in this log.
- Time alone can remove access on an unchanged view. [`earlier`](proofs/CredGrant.lean) proves that an account accepted at a later close time would also be accepted at an earlier one with the same rows. [`revoked`](proofs/CredGrant.lean) excludes a non-owner once every matching credential is absent, unaccepted or expired.

The account comparisons use decoded Account fields. Cryptographic authorization of those transactions is a separate obligation.

## A concrete history

[`CredScenario.tree`](proofs/CredScenario.lean) models an issuer 84 creating a credential of type 0x41 for subject 42. Owner 7 creates a domain with that requirement using ticket 19. Subject 42 accepts. The query follows the generated proof paths for both records.

| Query time | Result |
|---|---|
| 1010, the credential expiration time | Access succeeds. |
| 1011 | Access returns 148, `tecEXPIRED`. |

The theorem keeps a distinct-address premise. [A separate Lean evaluation](tools/codec/CredScenarioKeys.lean) and [Node calculation](tools/codec/scenario.cjs) produced the same two distinct [SHA-512Half addresses](evidence/scenario-keys.txt). This checks that particular premise computationally. It is no general collision-resistance claim.

A second branch tries to accept the pending credential at 1011. With the checked reset and cleanup inputs, the final result is 148 and the row disappears. An unsuccessful directory removal during the replay gives an unresolved state. The [partial history](proofs/CredBook.lean) returns no final projection in that branch.

## Proof map

| Module | Claim |
|---|---|
| [CredOrigin](proofs/CredOrigin.lean) | A creation establishes the issuer evidence. An acceptance preserves the issuer and adds the subject's consent. Deletion clears the live row. |
| [CredBook](proofs/CredBook.lean) | The per-key log changes exactly when the projected credential row changes. Every log entry starting from empty comes from the submitted events and passed dispatch. |
| [CredCount](proofs/CredCount.lean) | The signed charges and releases reconcile to the change in total units for any selector on owner and sponsor. This includes a transfer from issuer to subject at acceptance. |
| [CredDomainBook](proofs/CredDomainBook.lean) | Every live domain has a creator and a sequence of authorized changes. A deleted domain has no live history. |
| [CredAccess](proofs/CredAccess.lean) | The combined run projects to the two histories in their original order. A failed cleanup replay remains unresolved. |
| [CredGrant](proofs/CredGrant.lean) | Owner and credential evidence is necessary and sufficient for success of the modeled application check. |
| [CredStore](proofs/CredStore.lean), [CredBounds](proofs/CredBounds.lean) | The credential key and domain ID identify the addresses. Bounded inputs and metadata yield encodable outputs. |
| [CredTree](proofs/CredTree.lean), [CredBuild](proofs/CredBuild.lean) | Every change preserves canonical tree form and agreement at covered addresses. An address outside all attempted writes retains its original contents. |
| [CredProof](proofs/CredProof.lean) | The outputs recovered through the generated proof paths determine the same access results. `reconcile` sums the two owner journals and relates them to the final units in both maps. |

## Assumptions and remaining work

The starting tree and both maps are empty. Inputs are decoded and bounded as stated in [CredBounds](proofs/CredBounds.lean). The tracked addresses must be distinct. They include every event target, the queried domain and the credential slots read for each queried account, including absent records. The query time fits the 32-bit ledger clock. The journals require duplicate-free lists covering every attempted slot.

The model checks specialized rules with supplied account, signature-validity, issuer, sponsor, reserve, directory, common-invariant, rule and retention observations. Domain creation requires a vacant address. The model projects changes to credential and domain records. It leaves unchanged row data untouched, including metadata-only differences. The root is a root of this projection. Physical account balances, counters, directory pages, fee-only metadata, all other objects, and arbitrary intervening transaction families are outside it. The access query computes the decision on that snapshot. It does not commit any additional cleanup induced by a subsequent payment or exchange.

The [finite comparison](CredNative.md) exercises 10,114 cases against extracted methods at two optimization levels. It does not prove C++ correspondence for all inputs or that the observations are true on a particular network.
