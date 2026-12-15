# Credentials and permissioned-domain checks

[Credential field checks](proofs/CredentialPolicy.lean) · [Domain decisions](proofs/DomainAdmission.lean) · [Payment contracts](proofs/CredentialPayment.lean) · [Compiled Payment logic](Payment.md)

This extension starts with a valid, distinct-account native payment and overlays decoded CredentialIDs, a nonzero DomainID and a destination-tag presence bit. The destination already exists. It relates the payment-specific preflight and preclaim expressions to read results for credentials and the domain. It is separate from the [eight-field packet proof](Validation.md). It does not parse or sign these additional fields.

## Order and acceptance

1. `enabled` proves that the generated feature expression agrees with the credential and domain amendment requirements.
2. [Field validation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L132-L167) requires a nonempty, duplicate-free array with [at most eight IDs](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L284). With fixCleanup3_4_0 all IDs must be nonzero. `fields_iff` characterizes the helper and `flight_iff` proves the same criterion for the generated payment-specific preflight formula in this profile.
3. [Preclaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L384-L525) checks a required destination tag before credential results, then checks domain access. `claim_formula` proves that priority order over the packed word. Under the field checks, [every credential](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L168-L207) must exist, have the source as subject and be accepted. `valid_iff` and `bad_credential` characterize success and code 193. Expiration is intentionally checked later.
4. `verdict_iff` proves preclaim success exactly when the tag condition holds, all explicit credentials meet those requirements and both endpoints pass the applicable domain checks. The domain lookup uses the issuer and type requirements declared by that domain. Each endpoint can qualify as its owner.

## Expiration can be deferred

The [expiration test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L39-L45) uses the parent close time. At equality the credential is still live. Absent expiration defaults to the maximum UInt32. A missing domain gives no membership.

| Matching reads for a non-owner | Earlier membership test | Preclaim with fixCleanup3_4_0 | Application with normal cleanup |
|---|---|---|---|
| At least one unexpired, accepted row | Yes | Yes | Success |
| No live accepted row, at least one expired row | No | Continue for cleanup | Expired, 148 |
| Neither | No | No permission, 139 | Preclaim already declined |

The [earlier test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/PermissionedDEXHelpers.cpp#L22-L52) checks for a live accepted credential. The [new preclaim helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L209-L246) records expiration even before testing acceptance. A later live accepted row wins. `scan_formula` proves this behavior for arbitrary lists, including repeated requirements. `removed` and `preserved` prove that deleting precisely the expired rows preserves every live acceptance witness.

The [application branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L528-L556) and [domain check after cleanup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L336-L369) motivate the pair of results `authorized` and `deferred_only`. Given successful preclaim, the domain application gate succeeds exactly when both endpoints are owners or have live accepted credentials at the relevant keys. If this condition fails, the cleanup amendment must be enabled and the modeled gate returns 148. These theorems concern only the domain gate. Expiration of separately supplied CredentialIDs and deposit authorization are distinct decisions.

The model assumes the supplied lookups correspond to the typed keys, a stable view for both checks, successful cleanup of precisely the expired matches and no interference between distinct subject lookups. It leaves key derivation, directory and count updates, exceptions, error propagation during actual removal, persistence of cleanup and the full credential transaction lifecycle open.
