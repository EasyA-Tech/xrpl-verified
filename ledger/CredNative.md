# Comparing credential and permissioned-domain methods

The [offline runner](cred-test/cred_native.py) compared **10,114 distinct synthetic cases** at both `-O0` and `-O2` against the [Lean fixture](cred-test/CredFixture.lean). Both builds agreed byte for byte. The [report](evidence/cred.log) records phase statuses, retained effects, control counts and digests of the input and output streams.

| Extracted release code | Cases | Successful applications |
|---|---:|---:|
| [CredentialCreate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/credentials/CredentialCreate.cpp#L43-L186) | 1,524 | 134 |
| [CredentialAccept](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/credentials/CredentialAccept.cpp#L25-L137) | 2,304 | 104 |
| [CredentialDelete](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/credentials/CredentialDelete.cpp#L21-L95) | 5,408 | 356 |
| [PermissionedDomainSet](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/permissioned_domain/PermissionedDomainSet.cpp#L26-L139) | 854 | 404 |
| [PermissionedDomainDelete](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/permissioned_domain/PermissionedDomainDelete.cpp#L17-L74) | 24 | 2 |

In **28 more acceptance attempts**, the extracted method removed the expired credential and returned `tecEXPIRED`. The retained projection counts those removals separately from success. Across the credential cases it recorded 238 units charged and 488 released. Among the successful acceptances, 56 changed the sponsor, including changes to or from an unsponsored unit. Of the 404 successful domain sets, 256 created rows and 148 changed existing rows.

## Source and model correspondence

The runner checks twelve file digests before inserting release sections into the temporary [C++ adapter](cred-test/cred.cpp.in). Each primary build runs the original type-specific preflight, preclaim and doApply methods. The next phase runs only after a success. The output uses `999` for a skipped phase. The credential flags mask and domain set extra feature check are separate observations. The fixture invokes the selected methods directly so that both amendment settings can be compared.

* [CredActions](proofs/CredActions.lean) receives the same keyed row and observations. The comparison checks the three return codes, both released and charged owner and sponsor pairs, and all modeled credential fields. They include the subject, issuer, type bytes, URI, expiration, accepted flag, issuer and optional subject pages, and optional sponsor. Cases include missing fields and accounts, self-issuance, pseudo-accounts, duplicate rows, directory failure, reserve failure, third-party deletion and sponsor replacement.
* The C++ adapter uses the original [expiry check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L38-L45) and [two-directory deletion helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L77-L129). The parent close time is 100. The generated cases include absent, earlier, equal, later and maximum 32-bit expirations. Equality is still live. Acceptance checks the reserve before checking expiry.
* [CredDomain](proofs/CredDomain.lean) and [DomainCredentials](proofs/DomainCredentials.lean) supply the Lean domain checks and ordering. The comparison covers all modeled row fields, including each issuer and type in order, and the owner-count change. The original [checkArray and makeSorted](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L276-L331) use the pinned [Slice comparator](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/Slice.h#L27-L216). Python independently checks successful arrays by sorting the input pairs. Cases include all permutations of five pairs, equal issuers with different types, shared prefixes, bytes 127, 128 and 255, duplicates, and the ten-pair boundary.
* The runner also extracts the [sequence proxy](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L203-L218), [size limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L271-L290), [universal flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L40-L46), [accepted bit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L199), [return codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383) and [success predicate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L685-L690). Creation with a ticket tests the effect of `fixCleanup3_1_3` on the stored domain sequence.

## Controls

Seven temporary builds changed one operation each. The runner checks how many outputs differed from Lean.

| Change | Disagreements |
|---|---:|
| Reject equality at credential creation expiry | 216 |
| Treat equality as expired in the shared check | 152 |
| Omit removal of the prior sponsor during acceptance | 32 |
| Skip the owner-count release in credential deletion | 384 |
| Invert the domain sequence amendment condition | 48 |
| Reject the maximum accepted-credential count | 290 |
| Reverse the byte-string comparator | 344 |

## Replay

Run from the unpacked package root with Python 3.10 or later, Lean 4.19.0 and a C++23 compiler supporting `std::expected`. The default compiler is `clang++`.

~~~sh
python3 -B cred-test/cred_native.py
~~~

The default reads the included source archive and compiles the needed Lean modules in temporary storage. The optional `--lean-path` argument accepts a compiled module search path. Use `--release` for a local checkout of the pinned release and `--lean` or `--cxx` for executable paths. This comparison runs separately from the proof checker.

## Adapter limits

The ledger projection uses numeric accounts, one keyed row and synthetic directory outcomes. It supplies credential sponsor and reserve results and a fixed domain reserve of 150 with balances on both sides of the threshold and at equality. Owner operations record their requested changes. All failed writes project the prior state except the successful expired-acceptance removal. The surrounding reset and reapplication machinery is outside this test. Some synthetic contexts would not arise from a valid ledger.

The array duplicate check observes equality of supplied digest identities. One mode gives identical pairs equal identifiers and distinct pairs different identifiers. Another deliberately gives every pair the same identifier to test the equality branch. Neither mode computes a cryptographic hash. Domain and credential keylets are represented by their arguments or supplied identifiers. These finite comparisons exclude actual hashing, field decoding, account and sponsor accounting, physical directory storage, generic transaction admission and outer publication.
