# Constructing the XRP journal from before and after states

[How a selected view pays its fee](InvariantAccounting.md)

[JointJournal.lean](proofs/JointJournal.lean) · [Mixed XRP history](MixedXRP.md) · [Accounting invariants](Accounting.md) · [Release invariant code](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L93-L287)

The accounting proof needs a list of changes and a common list of entries left untouched. `JointJournal.comparison` constructs both lists. It reads each watched account, escrow and channel location before and after an edit. The slot tag distinguishes the three tables and `keys_unique` proves that the list contains no duplicate tagged locations. The supplied watch lists must cover the contributions required by the [mixed history proof](MixedXRP.md#which-changes-the-proof-admits).

| Projected contents | Emitted change | Shared entries |
|---|---|---|
| Absent on both sides | None | None |
| Added | Insertion of the new entry | None |
| Removed | Erasure with its final accounting fields | None |
| Equal on both sides | None | One copy of the original entry |
| Changed in place | Modification from old to new | None |

The before and after entry lists agree up to permutation with the old and new sides of this journal, each augmented by the same unchanged entries. This handles repeated users of the same account location. A flag-only update with identical projected balances contributes to the unchanged entries. Thus the journal is specific to XRP accounting. It does not identify every change to a serialized field.

`deletion_handler` ties the zero terminal account balance used by the journal to the [successful deletion projection](AccountDelete.md). Deleted channel and escrow fields may retain their old values. The [release visitor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L136-L205) excludes these on the after side of deletions. The projection excludes non-XRP amounts, sponsored fee pools and any other store outside its three tables.

## What the proof discharges

- `valid_move` derives the [selected invariant checks](proofs/Accounting.lean) on the generated journal from a mixed move. All per-slot holdings on both sides must be between zero and the initial supply cap, the charged fee must be below that cap, and the step must be covered by the stated authorization. The fee bound is strict. A fee equal to the cap does not meet this premise.
- `accumulation` gives the signed accumulator safety result for fewer than 2⁶⁴ watched slots under those holding bounds.
- `projected` constructs an accounting commitment with those exact changes and unchanged entries. The modeled header drop count is the watched total plus a fixed remainder. [The separate header theorem](MixedXRP.md#from-individual-edits-to-a-header) covers matching the drop count of a supplied header.
- `trace` and `complete` derive a sequence of accounting commitments and reconcile both the watched holdings and modeled header with total charges and authorizations. The bound must hold at every intermediate state.
- `example_trace` instantiates these commitments for [the seven checked edits](MixedXRP.md#a-checked-example), with two drops charged and two authorized. The zero-fee arithmetic examples make no claim of eligibility for real network submission.

This proof constructs the journal from the projection. Establishing correspondence to [the actual view iterator](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L84-L110), all field types, fees and invariant dispatch in a running server remains separate work.
