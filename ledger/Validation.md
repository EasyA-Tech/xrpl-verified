# Validator checks for one direct XRP payment

[The combined selector](PaySigned.md) runs these validation checks through invariant evaluation, fee-only retry and [successive child ledgers](PayProof.md).

[Main report](README.md) · [Final theorem](proofs/SignedClose.lean) · [Result fields](proofs/ValidatedClose.lean) · [Compiled functions](Payment.md) · [Replay](Implementation.md)

**A single successful packet now has one proof covering validation decisions, the two stored writes, the fee burn, the child header and a transaction inclusion proof.** This applies to a fixed rules snapshot, a fresh signature check and the first ordinary payment in a closed view. Both accounts already exist. The packet carries only the [eight fields](PaymentPacket.md) recognized by the parser. Broader cases have separate results below.

## Main claim

`SignedClose.result` takes a canonical initial state tree, separation of the account and ledger-history keys at the parent sequence, and a successful return of `ValidatedClose.check` using `SignedClose.config`. All of its conclusions use the **same** packet, sender, destination, marks and child block. The checker is executable. The [fixture](tools/codec/SkipFixture.lean) runs it at three ledger heights using a fixed public test tuple for the cryptographic operations.

1. The sender matches the supplied account derivation. [Signature encoding](SignatureEncoding.md) passes, and the selected library predicate accepts the exact message or digest. The network, nonzero transaction ID and amendment-dependent key tests pass.
2. The parent state digest matches the tree. The fee schedule comes from the inherited schedule or the decoded FeeSettings row. The packet, source and destination satisfy the [stored admission conditions](PaymentResult.md). The common and payment-specific stages return success.
3. Six decision contracts and five native-payment results agree with this execution, subject to the input mapping described below. In particular the modeled adapter outputs, interpreted as signed 64-bit balances, equal the balances in the exact rows written to the child state. The password-spent flag is cleared. The authorization call occurs exactly when the amount or destination balance exceeds the base reserve.
4. The child links to the parent, supply falls by precisely the fee, and the two changed rows are present at the computed account keys. The generated metadata has result and transaction index zero and uses at most 291 bytes. A path against the child header opens the exact packet-plus-metadata payload.

The success hypothesis limits the theorem to what the checker accepts. A separate necessary-and-sufficient result prevents an added validator guard from arbitrarily narrowing that set. [`ValidatedClose.refinement`](proofs/ValidatedClose.lean) proves, without the tree or separation hypotheses, that the same output is returned **if and only if** the [history builder](proofs/HistoryPayment.lean) returns it and the decoded packet satisfies all three conditions below.

| Additional condition | Reason |
|---|---|
| Node network ID ≤ 1,024 | This grammar omits NetworkID. Above the boundary `wrong_network` proves the checker always returns none. |
| SHA-512Half transaction ID differs from zero | The input is computed using the transaction-ID prefix and the packet bytes. There is no blanket nonzero-hash assumption. |
| With fixCleanup3_5_0, an Ed25519 key is absent from the ten-entry table and the encoded y-coordinate is reduced | [FlightKey](FlightKey.md) proves the numeric characterization for byte-valued inputs. |

The equivalence compares both builders with **the same configured signature predicate**. It does not imply that signatures accepted by an arbitrary predicate pass the stricter encoding tests. The configuration in the final theorem includes those tests.

## Construction and checks

[`Validation.select`](proofs/Validation.lean) independently reconstructs the admission test. It reads a canonical packet, fee inputs and account rows. It uses one snapshot for preflight and preclaim. The common preflight runs with the computed ID, generated feature and mask terms, rule-dependent encoding checks and the specific preflight result. Its validity input corresponds to [an empty cache](FlightValidity.md), with local processing already successful. [`CommonClaim.direct`](CommonClaim.md) handles sequence, local replay, authorization and fee funding before the payment-specific claim. The transaction set starts empty. The only field of the auxiliary policy used there is signer derivation. The remaining checks cover reserve funding, deposit authorization, sequence range, parent bounds, threading and the types of read records.

`Validation.stages_iff` characterizes zero for these three stages. `select_iff` proves the exact correspondence with the previous selector and the extra guards. `build_iff` lifts this through the rolling history update and block construction. The [common ordering](CommonFlight.md) follows [invokePreflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/Transactor.h#L701-L726) and [invokePreclaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L157-L220). A changed rule set can require [another preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L422-L515). The new builder assumes the rule set is unchanged. Its return type distinguishes the represented success from all other outcomes. It cannot diagnose an arbitrary rejected transaction.

## Connection to the machine checks

[The generator](machine/payment_terms.py) imports the eleven terms used by [the Z3 checker](machine/check_payment.py) and renders the expression trees as [Lean BitVec definitions](proofs/PaymentTerms.lean). It preserves widths, bit extraction, signed and unsigned comparisons, branching, arithmetic and sign extension. A comparison of a single extracted bit with one becomes `getLsbD`. The 32-bit formal arguments denote the values supplied before RV64 sign extension. SMT replay regenerates and compares the file byte for byte. [PaymentWord](proofs/PaymentWord.lean) constructs the observation words from the packet, rule bits and state reads. [NativeResult](proofs/NativeResult.lean) proves the successful arithmetic is in range, connects the deposit decision to the high half of the native context word and recovers the stored balances.

There are two different assurance boundaries. Lean checks the formulas and the above relations to stored state. The [machine checker](Implementation.md) compares the actual wrapper instructions to their specifications. The Python translation between representations, wrapper ABI, field projections and solver results are trusted. Lean does not check an RV64 execution proof for these payment wrappers. The wrapper sources replace portions of the validator with adapters and do not establish equivalence for a full production process.

## Separate extensions

| Extension | Result and boundary |
|---|---|
| [Open-view fees](LoadCharge.md) | The scaled minimum is characterized using load observations, privilege and overflow. The main theorem uses a closed view. |
| [Fee shortfall](ClaimLabels.md) | A same-snapshot ordinary reset can commit code 136, index zero and the capped charge with a verified proof path. This separate builder omits system edits and assumes no later override. |
| [New destination](AccountCreation.md) | The local conditions, sponsor counters, reserves and typed writes are modeled. The full creation transaction and metadata remain open. |
| [Domain and credential fields](CredentialPayment.md) | The generated preclaim expression is related to explicit credential and domain reads on a decoded extension. Storage cleanup and optional-field byte parsing remain open. |
| [Delegated payments](GranularPayment.md) | Checks mint and redemption permissions for IOUs and MPTs, including the crossing-zero rule. These checks require separate permission and ledger observations. |
| [Native preflight comparison](FlightNative.md) | 21,858 distinct cases match two C++ builds. [An additional comparison](EncodingNative.md) covers 806 encoding cases. These are finite tests. |

The validator's complete parser, rule transitions, transaction ordering, retry and failed-application paths, invariant machinery, database writes, crash recovery and distributed consensus are outside the main theorem. The signer derivation and curve libraries remain inputs. A passing synthetic replay cannot establish the reachability of its starting ledger or the safety of a deployed node.
