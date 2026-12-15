# Required AccountRoot fields after a payment

[RootEffects.lean](proofs/RootEffects.lean) applies direct payment and ordinary fee-claim effects to two existing [required-field rows](RootCodec.md). It constructs each [modified node](Footprint.md) from the old and new field values, the ledger key and the previous transaction reference. **In this profile the exact metadata size is at most 291 bytes for a successful payment or 151 bytes for a fee claim.**

## Account effects

| Row | Balance in drops | Sequence | Flags |
| --- | --- | --- | --- |
| Payment source | Subtract the amount and specified fee | Increment once | Unchanged |
| Payment destination | Add the amount | Unchanged | Clear the password-spent bit, preserving every other bit |
| Fee-claim source | Subtract the actual charge | Increment once | Unchanged |

Address and owner count are preserved. Both payment rows record the same new transaction ID and ledger sequence. A plain reset updates only its payer. These choices follow the [ordinary sequence rule](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L865-L879), [fee deduction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L983-L1008), [direct transfer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L796-L876), [flag definition](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L134-L141) and [plain reset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1399-L1481).

`payment_valid` and `reset_valid` require valid old rows, a ledger sequence below 2³² and a modeled applied payment or fee claim on those rows' projections. The latter already supplies a matching non-wrapping transaction sequence and funds bounds. `payment_projection` and `reset_projection` additionally assume a canonical initial tree and a reversible projected account codec. They establish that decoding the new row bytes and projecting the result gives exactly the model's corresponding account lookup. They do not equate the projected tree's digest with a full-record digest.

## Prior references and serialized length

The release [skips unchanged entries before threading](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L127-L159). `payment_modified` and `reset_modified` show that the source has already changed by its sequence, even for a zero charge, and a successful destination has changed by the positive credit. An AccountRoot with the required previous transaction field is a [threaded type](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STLedgerEntry.cpp#L132-L173). When the old ID equals the current ID the release leaves the thread alone, with a debug assertion that the old ledger number agrees. `Compatible` states that implication. No blanket ID freshness assumption is required.

[Threading](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L604-L636) emits the previous ID and ledger number only when the old ID is nonzero and differs from the current ID. Let the reference contribution for a row be 38 bytes in this case and zero otherwise. [Modified-node field selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L192-L227) supplies previous values of changed eligible fields and all eligible final fields. The two payment nodes are [sorted by ledger key](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/TxMeta.cpp#L251-L264) using [lexicographic order on big-endian bytes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L590-L609). Strict ordering requires distinct keys.

* `exact_payment` gives 210 bytes plus both reference contributions and 5 bytes if the destination's password-spent bit was set.
* `exact_reset` gives 104 bytes plus the payer's reference contribution and 9 bytes if the actual charge was nonzero.

These lengths include the 11-byte metadata envelope. They assume the modeled list contains all affected entries, only the required AccountRoot fields are present, and there are no extra metadata fields. The index and code must separately fit their fields and agree with execution. Applying these results to production requires connecting the supplied rows, keys, transaction hash, ledger number, journal, field matching and serialization to the implementation. Other entries, account creation, optional fields, sponsored fees, batches, tickets, persistent deletions and payment paths require additional proofs.
