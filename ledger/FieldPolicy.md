# Unchanged fields and amount validity

[Combined execution](JournalChecks.md) · [All checks](InvariantCoverage.md) · [Loan rules](LoanInvariant.md)

These are verdicts for two distinct release checks. They consume the same decoded terminal tree at each touched key. The first also consumes the prior tree. With enforcement enabled, the proof takes a passing verdict back to properties of individual fields and nested amounts.

## Which changes are allowed

The [release visitor and finalizer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1247-L1393) skip creation and deletion. For every other callback, a protected field must keep both its presence and its value. A missing field on both sides satisfies that comparison. The finalizer returns failure on a violation when `featureLendingProtocol` is enabled.

| Terminal type | Compared on every modification | Additional comparisons |
|---|---|---|
| All types | LedgerEntryType and LedgerIndex | None |
| LoanBroker, 136 | Nine broker fields, including Sequence and management fee rate | The full Flags value under V1_2 |
| Loan, 137 | Eighteen loan fields, including the fee rates, term and scale | Under V1_1, overpayment bit 18 stays constant and default bit 16 may only stay set or change from clear to set |
| Vault, 132 | The two common fields | Twelve vault fields under V1_1, including Asset, Account and ShareMPTID |

[The extractor](machine/immutable_table.py) checks the release cases, field order, flag masks and rule order. It resolves names through the release registry and regenerates [FixedTable](proofs/FixedTable.lean). The five lists have 42 comparisons covering 36 distinct field codes. [FieldMask](proofs/FieldMask.lean) proves that each mask tests exactly its list, even when lists overlap. [FieldPolicy](proofs/FieldPolicy.lean) proves the all-rows equivalence and invariance under reordering or removal of identical duplicates. Its history theorem composes preservation over a chain of accepted modifications under fixed rules.

**One distinction matters for reading this proof.** The [loan template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L563-L576) requires `sfLoanSequence`. The comparison list names `sfSequence`. The theorem `sequence` proves the latter lookup is empty for any loan accepted by the modeled release template. The field check alone gives no conclusion about the value of `sfLoanSequence`. No statement about possible writes by a transaction processor follows from this observation.

## How deep the amount check goes

The [recursive overloads](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1110-L1170) inspect the root at depth zero. An object passes its children to the general dispatcher at the next depth. An array calls the typed object overload on each element. That element's fields use the same depth as the typed object call. For example, the dispatcher sees a root field that is an array at depth one and an amount inside an element at depth two.

[AmountWalk](proofs/AmountWalk.lean) defines paths through these exact calls. Its `valid_iff` theorem characterizes acceptance by a maximum dispatch depth of ten and [two amount predicates](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L616-L626) at every reachable field. XRP magnitude is at most 10¹⁷ drops. An MPT amount is nonnegative with exponent zero and mantissa at most 2⁶³−1. Other assets pass these two predicates. Their full numeric representation has additional requirements outside the result.

- [Universal preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L403-L408) consumes the same walk on a transaction. `preflight_iff` connects its verdict to the list consumed by [CommonFlight](proofs/CommonFlight.lean). `formatted` discharges the depth premise from the earlier nested format check.
- [ValidAmounts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1395-L1424) examines terminal objects unless deleted. `check_iff` gives amount validity for every such entry when `fixCleanup3_2_0` is active. [EntryHistory](proofs/EntryHistory.lean) lifts this result to an entire projected ledger by keeping the previous tree on a silent key and installing the terminal tree on every live visit.

## What reached machine code

The [build](machine/fields.py) takes release expressions and functions and compiles [four adapters](machine/fields.cpp.in) to [fields.elf](machine/fields.elf). The [executor](machine/check_fields.py) checks all 207 instruction words in these functions and returns 175 terminal guards. The [four contract queries](evidence/fields/results.json) have no counterexamples under the machine model. Two in-memory changes, one to the maximum depth and one to the vault tag, each produced a contract mismatch.

| Function | Adapter input | Proof connection |
|---|---|---|
| `field_delta` | Two presence bits and a value comparison | [Presence and value](proofs/FieldMask.lean) |
| `fixed_entry` | One edit, type, two flag words, rule bits and a change mask | [Per-entry and collection verdicts](proofs/FieldPolicy.lean) |
| `amount_scalar` | Asset category, sign, exponent and magnitude | [Canonical predicates](proofs/AmountWords.lean) |
| `amount_node` | Type, depth, amount inputs and the recursive child result | [Composition over the tree](proofs/AmountWords.lean) |

[The generator](machine/field_terms.py) translates the expected SMT expressions to [Lean terms](proofs/FieldTerms.lean). The replay compares the generated text with the checked file. The Lean proof handles unbounded model magnitudes with a predicate-preserving out-of-range representative and records only whether the exponent is zero. It proves agreement with the dispatcher at every invoked depth up to and including the first rejected depth. Child verdicts and the traversal itself are composed in Lean.

The image isolates scalar logic. The adapter represents changed fields using synthetic unequal values once the comparison mask is known. Real field equality, presence, pointer validity, object storage, decoded tree shape, consistency with type tags and the amount decoder are assumptions. Each value code must represent the corresponding release equality class, including any required raw numeric readings. Logging, debug assertions and exceptional exits are outside these normal-return contracts. The compiler, source selection, model of instructions and expression translation have the limits described in [Implementation](Implementation.md).
