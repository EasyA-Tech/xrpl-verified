# What revocation changes

[DelegateDemo.order](proofs/DelegateDemo.lean) proves that **two histories can end with the same absent grant and different access decisions**. The difference is when the subject accepted an issuer’s credential. A successful revocation blocks later delegated acceptance. The model leaves an already accepted credential intact.

| Event | Acceptance first | Revocation first |
|---|---|---|
| Issuer 84 issues a credential to subject 42 | Pending | Pending |
| Subject 42 grants account 21 permission to accept | Grant present | Grant present |
| Owner 7 installs a domain requiring issuer 84 and type 65 | Domain present | Domain present |
| Subject replaces the grant and keeps the acceptance permission | Grant revised | Grant revised |
| Account 21 attempts acceptance on behalf of 42 | Succeeds before revocation | Returns −85 after revocation |
| Final proof path for the Delegate key | Absent | Absent |
| Access for 42 at close time 1010, exactly at expiration | 0 | 139 |

[DelegateScenario](proofs/DelegateScenario.lean) also checks a failed revocation. Failure of the observed destination-directory removal leaves permission available to the later acceptance. These examples use synthetic requests and observations. [The independent address check](tools/codec/delegate.cjs) compares the [Delegate key](evidence/delegate-bytes.txt) with the [two other keys](evidence/scenario-keys.txt). All three differ. The Lean statement for the example explicitly assumes that separation. The fixture computations supplement the proof.

## What the general theorem says

[DelegateProof.combined](proofs/DelegateProof.lean) quantifies over finite lists of grant changes, credential operations, domain operations and oracle submissions. It starts with empty projections. It connects the following facts for any returned state.

* The tree of Delegate, Credential and PermissionedDomain records is canonical. For every covered account pair, reading a generated path under the resulting SHA-512Half root retrieves exactly the grant computed from the history.
* A request occurs in the list selected for local execution exactly when it occurs at an admitted position. Dry runs are excluded. [DelegateFlow.position](proofs/DelegateFlow.lean) gives the ordered decomposition at a specified position even when identical requests repeat.
* The two-account access decision from the generated tree succeeds exactly when both accounts qualify under the current retained domain revision. For each non-owner this includes an accepted, unexpired credential matching that revision, issuance and any required consent. Every cited submission can be placed at a position where its checks passed.

[DelegateJoint.match_run](proofs/DelegateJoint.lean) proves this by relating two evaluations. One reads the current Delegate row through the tree for each change and each permission decision. The other uses a typed map of retained changes. [DelegateTree](proofs/DelegateTree.lean) proves that each write leaves the other family’s covered lookups unchanged. Credential and domain execution carries typed state alongside the tree. [DelegateAccess](proofs/DelegateAccess.lean) relates the evidence for each access decision to [the credential history theorem](CredProof.md). A selected request can still fail in local execution. Ambiguous post-reset cleanup makes both executions return no result.

[DelegateOrigin.submission](proofs/DelegateOrigin.lean) separately projects the selected oracle events into [oracle execution](OracleProof.md). For a document initially absent from a coherent oracle state, each live row has a last retained submission, with its own admission, timestamp and price facts. Oracle rows and counters live in that separate projection.

## How grants are tracked

[DelegateBook](proofs/DelegateBook.lean) models only retained, successful, non-dry changes. It proves exact replacement, removal, preservation for other pairs and a last change for every live row. Each such change passed the modeled nondelegated DelegateSet checks. [DelegateRights](proofs/DelegateRights.lean) traces permissions to that change under its amendment settings. A successful delegated permission check for an enabled ordinary type needs a currently eligible whole or granular permission. A retained empty list blocks both routes until the next retained grant.

[DelegateCount](proofs/DelegateCount.lean) sums the retained owner deltas for any selector on owner and optional sponsor. On a duplicate-free finite list covering all touched keys the sum equals the change in selected row count. From empty, each such net count lies between zero and the number of keys. Physical AccountRoot edits and shared reserve limits require further proofs.

## Evidence and limits

* [DelegateSet and source links](DelegateSet.md) cover registry declarations, dispatch, owner and directory observations. [Transaction-specific checks](DelegateGrant.md) include granular permission rules. The mixed history uses the whole-permission paths for credentials, domains and oracles.
* [Record codecs](DelegateRecord.md) specify the byte profiles and identifiers. [Native comparisons](DelegateNative.md) report the 10,311 selected cases, their controls and how to rerun them.
* Each history supplies its own rule snapshots, signature and common transaction observations, reserves, directory outcomes, metadata and surrounding retention decisions. The proof needs bounded encodable inputs, address separation across the chosen scopes and coverage of the queried records. It uses paths generated by the model. Independent untrusted paths require additional collision assumptions.
* Only this projected set of records is in the shared tree. The work leaves full transaction parsing, derivation of observations from the remaining ledger, general account and fee changes, other deletion paths, consensus and correspondence of the entire C++ implementation open.
