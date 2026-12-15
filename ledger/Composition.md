# How the proofs fit together

[Report](README.md) · [Exact Lean statements](evidence/statements.txt) · [Implementation checks](Implementation.md)

The modules below connect individual invariants. Each result is an implication in Lean. Its assumptions specify the inputs a concrete implementation would have to supply.

The [single-signature payment and child-ledger proof](Pipeline.md) covers a state-dependent schedule including fees, resets and exclusions. Its [examples](SealWitness.md) exercise each outcome. The direct-payment theorem below addresses a different scope with sorted transactions, multiple signatures and tickets.

## Direct payments in a canonical transaction set

[`successful_payments`](proofs/DirectPayments.lean#L113-L137) combines [ordering](Ordering.md), [authorization](Authorization.md) and [XRP accounting](Accounting.md). Start with one sender, one distinct existing recipient, a fixed signer list sorted by account, an initial counter with all live tickets below the next sequence, a fixed ordering salt and a list of decoded direct payments with distinct transaction IDs.

Sort by the modeled canonical order and run the [gate and balance update](proofs/DirectPayments.lean#L39-L66) in that order. The gate checks the sender, 1–32 signer records, key policy, quorum, sequence or ticket eligibility, counter bounds, amount, fee and funding conditions. Each transfer must be positive, pay its own nonnegative fee and leave enough starting funds for the transfer plus the larger of fee and supplied reserve. The recipient's balance must start nonnegative and the combined pre-balance must be within supply. The step cannot advance through a counter wrap.

**If the entire run succeeds**, every permutation of that same input produces the same final state after sorting. Each numeric sequence or ticket is used at most once and is spent at the end. All payments meet the modeled signer requirements. For arbitrary unchanged holdings in the rest of the ledger, Lean proves the following equations in drops.

```text
final recipient              = initial recipient + transfers
final sender + transfers + fees = initial sender
final header supply + fees   = initial header supply
final sum of stores + fees   = initial sum of stores
```

The [checked example](proofs/DirectPayments.lean#L138-L157) receives ticket 7 before sequence 9. Two transfers of 1,000,000 drops each, with 30 drops per fee, take the two balances from 10,000,000 and 2,000,000 to **7,999,940 and 4,000,000**. The header falls by 60 drops and the ticket is consumed. A second example rejects repeated use of the same ticket in this model.

The caller supplies key and account data, signature verification flags, ticket permissions and reserve inputs. The proof assumes a single continuous history, fixed authorization data, correct transaction ID attribution and a faithful mapping between the two accounts and the unchanged remainder. It allows any starting header, so agreement of the header and the holdings total needs initial equality. An empty result means the input is outside this successful projection. It does not predict a server result code. The full [Payment implementation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L796-L876), overlapping accounts, account creation, path payments, delegated or sponsored execution, retries, fallback and ledger persistence remain outside this composition.

## From validations to the state returned for one key

[`validated_lookup`](proofs/Finality.lean#L88-L116) applies [validation agreement](Consensus.md) and the [SHAMap lookup theorem](SHAMap.md). For two observations at **the same sequence**, the proof needs all of these facts.

1. Both observers have enough distinct trusted validations. For effective trust sets L and R, quorum sizes qL and qR and at most F faulty identities in the intersection, the sufficient condition is `|L ∩ R| + qL + qR > |L| + |R| + F`.
2. Each nonfaulty validator has one reachable sequence-gate history. Counted votes are genuine and lie in a shared expiry window per identity, with monotone local time. Restarts or independent copies of a signing key can invalidate this premise.
3. The two state roots commit to the compared trees. Equal hashes of the two candidate header preimages imply equal preimages. Along the two paths for this key, distinct nodes do not share a digest, including the empty marker.

The quorum argument forces one shared nonfaulty identity. The sequence gate then forces the ledger IDs to agree. The [ledger hash input](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/LedgerHeader.cpp#L60-L73) has a [four-byte domain prefix](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/HashPrefix.h#L11-L59) and 118 bytes of header fields. Lean proves that this 122-byte encoding is injective on the specified wire values. The compared headers therefore agree, including their state roots. The lookup result is the same byte payload or the same absence on both sides.

Wire equality only covers the values after width conversion. The proof abstracts SHA-512Half, verification of signatures, parsing, trust configuration and node storage. [`history_binding`](proofs/Finality.lean#L117-L143) also proves that two equally long, consecutively linked predecessor lists behind **an already equal tip** must match, assuming no hash collisions on the compared predecessors. The [cross-height result](Ancestry.md) establishes compatible histories under further checkpoint, information and quorum premises. Those premises still need a network-level justification.

## Signing messages and cached checks

[Signing.lean](proofs/Signing.lean) models [prefix selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Sign.cpp#L51-L73), the [single-signature input](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L175-L182) and the [multisignature input](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L581-L600). Its input is a byte string already serialized without signing fields. A multisignature appends the [signer's account](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Sign.h#L125-L133) at its fixed [20-byte width](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AccountID.h#L30-L35).

- `message_iff` characterizes equality of the signed bytes across both values of `fixCleanup3_4_0`. The effective role, serialized body and optional signer must match. With the rule enabled, `enabled_binding` makes the original role recoverable too. The ordinary transaction role is stable across the change. The C++ harness compares all 12 role, mode and rule selections with the Lean prefix bytes.
- `empty_cache_exact` proves that a modeled [two-slot cache](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/apply.cpp#L77-L115) returns exactly the verdicts of fresh verification for any finite sequence of rule settings, including changes in either direction. The proof uses `slot_compatible` to show that equal cache slots select identical messages for fixed requests.

One transaction ID fixes all requests, keys and signatures. The modeled presence of a non-primary request must match selection of the role-signature cache slot. The verifier is any fixed deterministic function of the resulting messages. The model uses serial updates and a single optional verdict per slot. It excludes batch paths, forced cache flags, local policy checks, races, hash collisions, signature algorithms, key derivation, object serialization and changes to any other validation rule. It does not supply the verification flags assumed by the payment proof.

## Proposal percentages at machine width

[DecisionWidth.lean](proofs/DecisionWidth.lean) compares the 32-bit quotient used by the [decision wrappers](machine/check_decisions.py) with the wider [proposal expression](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/consensus/Consensus.cpp#L92-L158). Two 16-bit counts may each increase by one for a proposing node. The denominator is at most 65,536 and the numerator at most 6,553,600. When peers are present, both widths give the same exact integer quotient. `reached32_iff` connects the result at 80% to the mathematical [decision predicate](Consensus.md). With no peers the guard takes a separate branch, so this argument never transfers a division-by-zero convention between Lean and RISC-V.

## Declarations and wire bytes

[The catalog generator](tools/catalog.py) preprocesses the [protocol macro files](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro), recovers codes and common fields, checks generated wrapper tags and references, and computes amendment identifiers from their names with SHA-512Half. [Catalog.lean](proofs/Catalog.lean) checks the resulting lists, including retired amendment identifiers. See the [per-type inventory](Coverage.md). The input pipeline, including the C++ preprocessor and hash computation, is trusted for correspondence to the source.

[Codec.lean](proofs/Codec.lean) characterizes successful reads of canonical field identifiers and variable-length headers, in both directions. For type and index in 1–255 and lengths in 0–918,744 the corresponding parsers recover the values and preserve an arbitrary suffix. A different valid header cannot be a prefix of another. `framed_roundtrip` recovers a field, payload and remaining input when the encoded length is the payload length. This theorem assumes the payload boundary and does not validate payload contents.

[Wire.lean](proofs/Wire.lean) applies the generic codec to the extracted declarations. The [wire report](Wire.md) distinguishes real field headers from a projection that concatenates just the headers. The [C++ bridge](tools/bridge.py) exercises the [release codec](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L210-L345) separately. Full object parsing, required-field validation, nested arrays, numeric canonicalization and byte-for-byte reserialization of arbitrary transactions remain open.
