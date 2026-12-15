# Payment decisions and a direct XRP transfer

The checks cover **11 compiled Payment entry points**. A second set of checks connects these to **seven compiled Transactor entry points** on shared inputs. For a direct XRP transfer satisfying the conditions below, the combined checks characterize local success, the two new balances, fee deduction, sequence increment and the effect of a local payment failure.

The [Payment results](evidence/payment/results.json) record 11 unsatisfiable counterexample queries and three satisfiable negative controls. The [flow results](evidence/flow/results.json) record nine unsatisfiable counterexample queries and six satisfiable examples. Both use Z3 4.13.4. A separate command-line Z3 replay reproduced all 26 saved SMT answers. The three negative controls run in memory during the Payment check.

## What was compiled

[payment.py](machine/payment.py) copies the selected C++ bodies or fragments unchanged from rippled 3.5.0 at `fc46e966d221aea0b78d9d3088c5c0be4151b79f` into [payment.cpp.in](machine/payment.cpp.in). It compiles this adapter for RV64 Linux musl with C++23, optimization level 2, `-fwrapv` and assertions disabled. The resulting [payment.elf](machine/payment.elf) has SHA-256 digest `f4de5144d5b473b833bf23f5500c50905f5615b5ab6a1c94d658a4c5fdb3516b`.

[verify.py](machine/verify.py) explores the machine instructions up to each return. For each symbol, [check_payment.py](machine/check_payment.py) asks whether some input has no terminal guard or a terminal guard whose return value disagrees with the separately written contract. The per-symbol queries use the entire input word domain, with 32-bit arguments sign-extended according to the RV64 calling convention. Boolean results are zero or one. Numeric transaction results use zero for success. The checker also changes one instruction at a time in memory in `single`, `native_code` and `native_dst` and requires each changed function to fail its contract.

[The Lean connection](Validation.md) now regenerates these eleven contracts as BitVec terms and specializes them to the stored direct-payment model. [Credential and domain reads](CredentialPayment.md) provide a separate specialization for an extended decoded payment. The translation is trusted.

## Six decision contracts

| Symbol | Checked decision | Release code |
|---|---|---|
| `features` | Credential IDs require Credentials. A DomainID requires PermissionedDEX. Both implications must hold. | [checkExtraFeatures](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L86-L95) |
| `flag_mask` | The disallowed flag mask is `0x3ffdffff` for an MPT destination with MPTokensV2 off, otherwise `0x3ff0ffff`. | [getFlagsMask](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L97-L111) |
| `flight` | The first applicable preflight result from the ordered rules below, falling through to the supplied credential field result. | [preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L113-L295) |
| `claim` | The first applicable preclaim result for destination, path size, credentials and domain membership. | [preclaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L384-L525) |
| `single` | A matching regular key succeeds. Otherwise a signer other than the master gives −196. A disabled master gives −188. The enabled master succeeds. | [checkSingleSign](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1122-L1152) |
| `deposit` | If credential IDs are present, propagate a cleanup error first, then return 148 on detected expiration. A supplied destination with DepositAuth, distinct parties and no account preauthorization requires the supplied credential authorization result or gives 139 without credentials. Otherwise succeed. | [checkDepositPreauth, cleanupExpiredCredentials and verifyDepositPreauth](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L371-L432) |

The adapter imports the release's transaction result types and selected flag constants. It reconstructs the ordinary mask from [universal flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L40-L46), the [four Payment flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L103-L108) and the [mask construction rule](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L271-L277). The feature and mask checks are separate from `flight`.

### Preflight and preclaim priority

The following groups are evaluated in order. The complete predicates and numeric results are in [phase_contracts](machine/check_payment.py).

1. Preflight checks MPTokensV1 availability for MPT destinations, then sponsorship support, incompatible flags, prohibited SendMax or Paths and the native amount requirement for sponsored creation.
2. It checks pre-V2 MPT paths, a zero DomainID under fixCleanup3_2_0 and inconsistent pre-V2 asset pairs.
3. It checks legal amounts, a nonzero destination, positive explicit SendMax and destination amount, invalid assets or currencies, and a redundant same-token self-payment without paths.
4. It rejects SendMax for direct XRP, prohibited paths, direct XRP partial payment, prohibited quality limits and prohibited suppression of default paths. DeliverMin requires a partial payment, a legal positive minimum of the same asset and a minimum at most the target. Canonical path checks under fixCleanup3_5_0 precede credential field checks.

For preclaim, a missing destination first rules out a non-native amount. A partial payment to a missing destination gives −393 on an open view or −177 in a closed BatchV1_1 inner transaction. Creation below reserve without sponsorship gives 125. An existing destination rejects sponsored creation before checking its destination tag requirement.

When Paths or SendMax is present or the destination amount is non-native, more than [six paths or eight elements in a path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/transactors/payment/Payment.h#L20-L25) gives −397 on an open view or −176 in a closed BatchV1_1 inner transaction. Both this size check and the partial-payment view check can fall through on other closed views.

A nonzero credential validation result takes precedence over DomainID checks. With fixCleanup3_4_0, the domain must exist and each party must be the owner or have domain result 0 or 148. The latter defers expiration handling to [the omitted start of doApply](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L528-L553). With the fix off, both legacy membership observations must hold. Equal parties share a membership result. Failure of the applicable domain check gives 139.

### Observation words

The first four symbols share a 64-bit observation word. Each row lists meanings in ascending bit order, starting from bit zero. Source amount observations describe the already resolved maximum source amount. The adapter substitutes these observations for [getMaxSourceAmount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L63-L84).

| Bits | Observations |
|---|---|
| 0–4 | Credentials, PermissionedDEX, Sponsor, MPTokensV1, MPTokensV2 |
| 5–8 | fixCleanup3_2_0, fixCleanup3_5_0, fixCleanup3_4_0, BatchV1_1 |
| 9–12 | Native destination amount, native source amount, minimum asset differs from destination, destination asset differs from source |
| 13–19 | Bad destination and source assets, bad destination and source currencies, equal tokens, MPT destination and source |
| 20–24 | Nonpositive destination, source and minimum, minimum above target, target below reserve |
| 25–28 | Legal destination, source and minimum, canonical paths |
| 29–33 | Presence of Paths, CredentialIDs, DestinationTag, DomainID and SendMax |
| 34–37 | Zero destination, destination equals source unless zero, zero domain ID, DeliverMin present |
| 38–42 | Destination exists, domain exists, tag required, owner is source, owner is the distinct nonzero destination if source is not owner |
| 43–46 | Open view, legacy source and destination membership, parent batch ID present |

The flags argument uses bits 16–19 for no direct path, partial payment, limit quality and sponsored account creation. Credential results, path count, longest path length and both domain results are separate 32-bit inputs. The path iterator exposes a single representative longest path. Matching a real set requires the true count and maximum, using length zero for an empty set.

The other two symbols use separate words. For `single`, bits 2, 3, 5 and 20 denote a regular key present, a regular key matching the signer, a master signer and a disabled master. For `deposit`, bits 0, 1, 4, 5, 6 and 24 denote credential IDs, account preauthorization, expiration, equal parties, a supplied destination entry and DepositAuth. Cleanup and credential authorization results are separate inputs.

## Five projections of the native XRP branch

Each projection compiles the [direct XRP tail of doApply](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L796-L877) with separate source and destination entries. Arguments are pre-fee balance B, current source balance S, destination balance D, amount A, account reserve R, fee F, base reserve T and a context word. Bits 0, 1, 2 and 16 mean source pays, source exists, destination is a pseudo-account and destination password flag is set. The upper 32 bits supply the deposit helper's signed result.

The required amount is A + max(R, F) if the source pays and A + R otherwise. The small-deposit exception holds exactly when D ≤ T and A ≤ T.

| Symbol | Return contract |
|---|---|
| `native_code` | Missing source gives −192. Insufficient B gives 104. A pseudo-account gives 139. Otherwise the exception gives success and the remaining case returns the supplied deposit result. |
| `native_src` | S − A on success, S on failure |
| `native_dst` | D + A on success, D on failure |
| `native_password` | The password flag remains set exactly when initially set and the transfer failed. |
| `native_auth` | The helper is called exactly when the source exists, B suffices, the destination is ordinary and the exception does not hold. |

These standalone contracts use signed comparisons with 64-bit wrapping arithmetic. They allow independent B and S. Release [STAmount arithmetic](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L374-L403) and [XRPAmount arithmetic](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XRPAmount.cpp#L12-L37) require additional care about compatible assets and overflow. The composed checks impose bounds and compare the actual machine outputs to widened arithmetic.

## Composition on a shared transfer

[check_flow.py](machine/check_flow.py) symbolically executes both ELF files afresh. It substitutes shared inputs into guarded return expressions. It feeds the [Transactor](Transactor.md) fee balance to the native source and the deposit result to the native context. The seven Transactor symbols are `check_seq`, `check_prior`, `consume_code`, `consume_seq`, `fee_code`, `fee_balance` and `fee_update`.

**Domain.** The transfer is between distinct existing entries with the source paying its own fee. There is no ticket, prior ID requirement, last-ledger field, duplicate, delegate, sponsor, path, SendMax, DeliverMin, domain, credential, destination tag or transaction flag. Native asset and legal-amount observations are supplied. All nine rule bits, the signer's key observations and destination restrictions can vary. With amounts in drops and M = 10¹⁷, the constraints are

- B ≥ 0, D ≥ 0 and B + D ≤ M
- 0 < A ≤ M, 0 ≤ F ≤ B and F < M
- R ≥ 0, T ≥ 0 and R + A < 2⁶³
- Both sequences are unsigned 32-bit words. The account sequence is below 2³² − 1.

The two reserves are independent inputs. This domain allows a zero fee and an amount the source cannot cover. The sum bound is a condition on two balances.

**Admission** means the feature, mask, preflight, preclaim, single-key, sequence, prior, consumption and fee checks all pass. **Acceptance** additionally requires native success.

| Counterexample query | Property under the domain |
|---|---|
| [complete_paths](evidence/flow/complete_paths.smt2) | Every specialized call has a terminal guard. |
| [admission](evidence/flow/admission.smt2) | The mask is `0x3ff0ffff`. Acceptance is equivalent to equal sequences, a matching regular key or enabled master signer, no required tag, B ≥ A + R, B ≥ A + F, a non-pseudo destination and deposit permission. Permission means DepositAuth is off, account preauthorization exists or the small-deposit exception holds. |
| [fee_and_sequence](evidence/flow/fee_and_sequence.smt2) | On admission, S + F = B, the fee update occurs exactly for a nonzero fee and the account sequence increases by one without wrap. |
| [debit](evidence/flow/debit.smt2) and [credit](evidence/flow/credit.smt2) | On acceptance, the final source balance is B − F − A and the destination balance is D + A. |
| [reserve](evidence/flow/reserve.smt2) | On acceptance, the source retains at least max(0, R − F). Fees may reduce the balance below R. |
| [destination](evidence/flow/destination.smt2) | On acceptance, the destination balance lies in [0, M], its password flag is cleared and the deposit helper runs exactly outside the exception. |
| [local_failure](evidence/flow/local_failure.smt2) | On admission followed by native failure, S, D and the destination password flag are preserved. The result is 104 for insufficient funds and 139 otherwise. |
| [conservation](evidence/flow/conservation.smt2) | On fresh signed 64-bit words widened to 67 bits, (B − F − A) + (D + A) + F = B + D. Substituting the two proved balance equations yields conservation including the fee on acceptance. |

Six satisfiable queries exhibit success, code 139, code 104, a protected small deposit without preauthorization, a protected preauthorized deposit that invokes the helper, and an authorized signer with unequal sequences and failed admission. Code 139 can include a pseudo-account. Unequal sequences need not be the only cause of failed admission in that example.

## Interpretation and replay

The checks trust the machine model, solver, extraction, adapters and mapping of observations to real ledger data. Arbitrary word combinations can be inconsistent with a real transaction. The key check assumes signer identity and omits cryptography. Credential cleanup is represented by its result. These checks omit parsing, actual storage, reserve calculation, fee admission, account creation, the [earlier branch selection and payment engine](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L555-L795), commit, reset, rollback, fee destruction and global supply. Local failure preserves the post-fee state at entry to the native branch. The eventual ledger outcome is outside this check.

From the package root, with Python and the Z3 bindings installed, replay both checks against the supplied binaries. To rebuild the Payment binary first, run `python3 -B machine/payment.py "$RELEASE" "$scratch"` after creating the scratch directory, then use the resulting `"$scratch/payment.elf"` in both commands. The rebuild requires Zig and the pinned source tree.

```sh
scratch=$(mktemp -d)
python3 -B machine/check_payment.py machine/payment.elf "$scratch/payment"
python3 -B machine/check_flow.py machine/payment.elf machine/transactor.elf "$scratch/flow"
```
