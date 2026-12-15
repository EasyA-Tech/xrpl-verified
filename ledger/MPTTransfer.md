# Public token transfers

[Balance conservation](MPTBalance.md) · [Clawback](Clawback.md) · [Joint journal](JournalChecks.md)

## What acceptance implies

For one issuance with at least one decreasing and one increasing holder, `MPTTransfer.bilateral` proves the following under enforcement, outside the privilege override, and with fewer than 65,536 distinct observed holders for that issuance.

- The issuance read succeeds. It permits transfers or a release waiver applies.
- If the transaction meets the DEX test, the issuance permits trading.
- Every holder counted as moving is authorized under the release branch for that holder. Each is unfrozen or qualifies for the loan-default freeze exception.

The theorem concerns changes measured by the [release finalizer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/MPTInvariant.cpp#L954-L1099). It does not infer a two-sided transfer from a single balance change. A missing prior amount contributes zero. A missing terminal token observation produces no movement. If the token is present but its optional amount field is absent, the decoded amount is zero. A terminal object in the deletion callback still counts as an observation.

## Reconstructing each observation

1. [MPTIndex](proofs/MPTIndex.lean) models the [visitor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/MPTInvariant.cpp#L878-L920) over ordered keyed callbacks. The issuance and holder lists have no duplicates. Membership means the pair occurred on at least one side. The last prior write and last terminal write are selected independently. The two authorization caches use the last applicable prior record. The proof `empty_deleted` relates a list test to every possible deletion-key lookup.
2. A [token key](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L581-L596) uses two hashes. The first input is namespace 126 followed by the 24-byte issuance ID. The second uses namespace 116, that 32-byte digest and the 20-byte holder ID. [JournalSupply](proofs/JournalSupply.lean) proves that the balance and transfer models use the same first hash input. The hash function is explicit and defaults to the [SHA-512Half model](SHAHalf.md).
3. [MPTHolders](proofs/MPTHolders.lean) formalizes the [authorization decision](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/MPTInvariant.cpp#L922-L951). A cached false for a touched ordinary account takes priority over the post-state pseudo-account lookup. A pseudo-account passes. For a deleted token, the cached authorization bit matters only when authorization is required. Otherwise the decision uses the supplied result of `requireAuth`.
4. The [loan-default lookups](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/LendingHelpers.cpp#L240-L274) reuse the loan, broker and vault observations from [FreezePolicy](proofs/FreezePolicy.lean). The vault asset's MPT identity is an extra observation. The absent currency projection and the supplied MPT identifier must describe the asset of the same vault. The broker and vault accounts are exempt from the freeze test for that asset but still need authorization. With `fixCleanup3_5_0`, the matched issuance also has an issuance-wide CanTransfer waiver. `waiver` and `dex_iff` give the exact rule and transaction tests.
5. [MPTTransfer](proofs/MPTTransfer.lean) computes both unsigned 16-bit counters and proves equivalence to a condition on the two filtered holder counts modulo 65,536. It proves invariance under permutations of the resulting holder list. The original callback order still matters to last writes.

## Failure and supply

The check bypasses transaction 31, the [OverrideFreeze privilege](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L353-L362). Otherwise `featureMPTokensV2` or `fixCleanup3_4_0` enables rejection. With the latter fix, an unsuccessful result forbids a recorded token deletion and requires both holder counters to be zero. Under the holder-count bound, `no_movement` then excludes every measured change on that issuance. Without the bound, the equivalence theorem uses modular counts.

[TokenProjection](proofs/TokenProjection.lean) derives the public amounts and issuance IDs for three checks from one pair of typed records. [JournalLinks.failed_token](proofs/JournalLinks.lean) combines failure-time protection of one holder with zero net change and equal observed outstanding amounts, for an ordinary transaction covered by the balance check. The transfer rule uses the public amount. The balance rule includes locked amounts as well.

The [structural cross-check](tools/transfer_table.py) checks selectors, tags, namespaces, counter declarations and constants. Decoding, flags, payment asset equality, actual ledger lookups, coherent account identities, helper return values and cryptographic properties of the hash remain correspondence obligations. The verdict assumes normal helper returns and excludes logging and exceptions. The C++ maps are represented by finite support and last-writer lookups. No result here proves confidential token cryptography.
