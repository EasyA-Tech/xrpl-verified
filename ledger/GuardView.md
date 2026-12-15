# Fourteen checks on the same ledger changes

[Summary](README.md) · [Protocol coverage](InvariantCoverage.md) · [Combined result](proofs/GuardMachine.lean) · [Per-key history](proofs/GuardBounds.lean) · [Worked example](proofs/GuardExample.lean) · [Reproduction](Implementation.md)

**A modeled application can create at most one account at a previously empty key. An included fee claim cannot create any.** This holds for the selected table, after all modeled retries. With `fixCleanup3_1_3` enabled for each included step, the proof also preserves the account and native escrow bounds at every key through any finite history starting within those bounds. It reconciles the XRP total and fees over the affected keys.

## Why the view matters

The [checked example](proofs/GuardExample.lean) starts from a synthetic account with 100 drops. A proposed payment charges two drops and opens an account with twenty. The supplied ledger sequence is 1,000. The two inputs differ only in the sequence observation supplied for the destination key. Both the proposed table and the fee-only table pass the XRP arithmetic checks.

| New sequence | Included result | Sender | Destination | Burn |
|---:|---|---:|---|---:|
| 1,000 | 0, success | 78 | 20 | 2 |
| 1,001 | 147, fee claim | 98 | Absent | 2 |

`outcomes` computes both results using the typed checks. `actual` establishes the application and table premises, `both` proves the bounds in each output and `words` proves the same two decisions after substituting the generated bit-vector formulas. The example supplies the commands, initial successful local result, rule set, other callback results and metadata decisions. It does not demonstrate a signed transaction that passes reserves, authorization or the rest of the validator.

## What the model computes

The [protocol tuple](InvariantDispatch.md) has 33 members. The [table model](StateTable.md) orders journal entries by key and includes the terminal fields of an erased object. [GuardView.aligned](proofs/GuardView.lean) proves that each list of enriched rows projects back to that same ordered journal. The key used for the read comes from the state table. The additional field values and view queries are observations.

| Protocol members in release order | Computed conditions |
|---|---|
| 1–6 | [Transaction fee, deletion privileges, deleted account cleanup, ledger types, account balances and aggregate XRP change](InvariantAccounting.md) |
| 7–9 | [No XRP on trust lines, deep freeze requires ordinary freeze on that side, and restrictions on frozen transfers](FreezeTransfers.md) |
| 10–11 | [Offer signs and native pairs, escrow amounts, MPToken holdings and issuance fields](InvariantAmounts.md) |
| 12, 22 and 30 | [Account creation, pseudo-account fields and owner links, and account removal for deleted objects](InvariantCreation.md) |

This layer accepts 19 more protocol answers as inputs. The [combined model](JournalChecks.md) supplies fourteen of them and [ProtocolView](ProtocolView.md) computes the final five. Setup, reads, visit exceptions and the transaction-specific callback are observations as well. A separate [source check](tools/invariant_table.py) finds trivial transaction-specific bodies for the registered transactors. The general callback model can still represent other inputs.

[GuardRoute.code](proofs/GuardRoute.lean) proves the relationship between an included result and the selected pass. The first attempt uses the result after persistent processing. The invariant retry uses 147 and the metadata retry uses 145. `identify` proves the final table uses the observations for that stage and the actual result code. `same` shows that adding the checks preserves the candidate's commands, ledger rows and accounting journal. The extra checks can affect which candidate survives.

The [rules guard](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1689-L1690) installs the view snapshot. The [feature lookup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Rules.cpp#L199-L210) uses its fallback argument when there is no current snapshot. `GuardView.current` models the true fallback for the three relevant calls. The joint run uses an installed snapshot throughout a pass. Both amendment modes have explicit conditions. In particular, the proofs of strict bounds for every affected native escrow use the enabled setting.

## From the checks to the ledger state

1. [GuardBounds.checking](proofs/GuardBounds.lean) obtains a successful balance scan and all eight additional predicates directly from an included result. This step does not use a prior bound on the journal totals. `fold` isolates the balance flags from the accumulator. The account fields need only fit signed 64-bit words.
2. With the fix active, `fields` derives the supply bounds on account and escrow contributions. Channel remainders and prepaid sponsorship fees still require external bounds of ±10¹⁷ drops. `admissible` supplies the earlier [accounting theorem](InvariantAccounting.md) with the bounds it needs, using the computed results for accounts and escrows. The typed native escrow check uses mathematical integers. Its compiled counterpart separately needs representable inputs.
3. [GuardState.projections](proofs/GuardState.lean) ties each emitted change to its before value and its live result at the same key. `birth` maps a newly occupied account key back to the creation check. `unique` proves that two such keys must coincide even if the account projections contain identical fields. `claim_no_birth` excludes this change for any nonzero included result. The claims concern the retained state, excluding transient work.
4. `GuardBounds.history` takes an initial state with all account balances in [0, 10¹⁷] and all native escrow amounts in (0, 10¹⁷) drops. Its conclusion combines these bounds on the final state, the frame outside the affected keys, the total fee bound and exact XRP reconciliation over the affected keys plus any extra keys. The history can include discarded steps whose state is carried forward. The lemma covers finite chains and makes no claim about which future transactions will be admitted.

## Six compiled contracts for five checks

The [extractor](machine/guards.py) copies [the offer and escrow visitors and finalizers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L286-L428) and [the two trust-line checks and account creation check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L660-L813) into a [scalar C++ adapter](machine/guards.cpp.in). The compiler can discard unused fields. For example, the account creation visitor contributes only its count to the compiled result. The [ninth binary](machine/guards.elf) contains 175 instruction words with 54 terminal guards.

| Symbols | Contract on the supplied fields |
|---|---|
| `line_issue`, `line_freeze` | Return the trust-line decision after one terminal row, given its tag, the incoming error flag, the amendment bit and either two XRP markers or the 32-bit flags. |
| `offer_check` | Combine the prior error with the sign and native-currency tests on both sides of each applicable offer, including an absent pre-image. |
| `escrow_check` | Check prior and terminal escrow amounts plus the applicable issuance or holder fields, including optional locks and both update rules. |
| `create_count`, `create_check` | Increment a 32-bit counter modulo 2³² on a new root and return it zero-extended. Separately test the count, sequence, flags, privilege bits, success bit, pseudo-account marker, ledger height and amendment bits. |

The [solver script](machine/check_guards.py) checks every input combination of the declared widths against the [instruction model](machine/verify.py). Boolean registers are canonical. The two constant `LD` instructions read the same aligned read-only doubleword. The model combines two little-endian words and rejects a nonconstant address or a load outside that segment. The [results](evidence/guards/results.json) include two negative controls changing the trust-line type and the account flag mask.

[GuardTerms](proofs/GuardTerms.lean) is [generated](machine/guard_terms.py) from the six expected return expressions. [GuardLines](proofs/GuardLines.lean), [GuardOffers](proofs/GuardOffers.lean), [GuardEscrow](proofs/GuardEscrow.lean) and [GuardCreation](proofs/GuardCreation.lean) connect these terms to the typed folds. [GuardMachine.substitute](proofs/GuardMachine.lean) proves equality of the configured attempts, including the finalizer functions, when all three candidate views meet the width conditions. Hence outcomes and selected views agree even when a trial fails. `chosen_width` only concerns an already accepted view and cannot on its own justify substitution on discarded candidates.

## What remains assumed

* Fewer than 2³² callbacks in the retained view, valid table execution, a fresh fee counter, appropriate cleanup gates, a feasible reset payer and bounded fee inputs. See [the exact input conditions](proofs/GuardBounds.lean).
* Faithful view construction, field reads, lookups, flags, amendment settings and metadata decisions. On a deleted root the marker observations refer to the original root for cleanup. On a surviving or newly created root they describe the terminal root. Consistency across observations is still an obligation.
* Normal completion of the projected C++ operations. The transfer check requires signs that agree with the actual balance arithmetic. The adapters replace object access, privileges, library amounts and logging. The creation counter is checked separately from the captured fields.
* The correspondence from real server execution to scalar inputs, instruction semantics and formula translation remains trusted. These proofs do not establish that a live validator uses these binaries, that dependencies and storage behave correctly or that all remaining checks hold.
