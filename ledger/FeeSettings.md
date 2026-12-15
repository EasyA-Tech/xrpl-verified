# FeeSettings and the account reserve

[FeeSettings.lean](proofs/FeeSettings.lean) models the fee-setting part of [Ledger::setup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L631-L702) in rippled 3.5.0 and connects its result to [StoredPolicy](StoredPolicy.md). **A stored fee field may be absent.** For the base fee, reserve base and owner increment, absence preserves the corresponding value from the incoming schedule. A missing ledger entry leaves the entire schedule unchanged.

## Decoded fee decisions

`Fields` contains all ten [fee and extension fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L302-L319). The theorem `setup_iff` gives necessary and sufficient conditions for the local checks to succeed on a present entry, together with the exact resulting schedule.

| Stored fields | Local behavior |
| --- | --- |
| BaseFee, ReserveBase, ReserveIncrement | Each present integer replaces one component. These fields remain readable after XRPFees activation. |
| ReferenceFeeUnits | Ignored by this reader, including when deciding whether the old format is present. |
| BaseFeeDrops, ReserveBaseDrops, ReserveIncrementDrops | Every present amount must be native XRP. Any of these fields requires XRPFees and excludes the three legacy fee fields. |
| GasLimit, BytecodeSizeLimit, GasPrice | Any of these fields requires SmartEscrow. When enabled and the entry exists, each missing component uses its [protocol default](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Fees.h#L26-L30) of 1,000,000, 100,000 or 1,000,000 respectively. Explicit zero remains zero. |

`signed` interprets the unsigned 64-bit legacy BaseFee on [assignment to the signed 64-bit XRPAmount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/XRPAmount.h#L31-L67), subtracting 2⁶⁴ for values at or above 2⁶³. The other two legacy values are unsigned 32-bit quantities. Modern amounts are supplied as already decoded [signed native drops](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L273-L285) or a non-native marker. Decoded success alone does not establish nonnegative values. `policy_iff` proves the projection to `StoredPolicy.Fees` succeeds precisely for the matching nonnegative reserve and increment. It places no restriction on the transaction base fee, which the reserve calculation does not use.

## Canonical byte profiles

The codec covers three explicit profiles of the [ledger template](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L302-L319), each with [common fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/LedgerFormats.cpp#L11-L21) LedgerEntryType 0x0073 and Flags zero. Threading, sponsorship, extension fields and LedgerIndex are absent. The complete profiles follow the two [initialization branches](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L184-L210) when all values fit and SmartEscrow fields are omitted.

| Profile | Additional fields in serialized order | Total bytes |
| --- | --- | ---: |
| Blank | None | 8 |
| Legacy | [ReferenceFeeUnits, ReserveBase, ReserveIncrement](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L81-L83) as UInt32, then [BaseFee](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L140) as UInt64. ReferenceFeeUnits is fixed to [10](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Fees.h#L9-L11). | 35 |
| Drops | [BaseFeeDrops, ReserveBaseDrops, ReserveIncrementDrops](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L276-L278), each a [canonical native amount](NativeWire.md) between zero and 10¹⁷ drops inclusive. | 38 |

`release_legacy` and `release_drops` expand the bytes using the existing field header and numeric codecs. `decode_iff` and `injective` prove exact recognition and uniqueness for valid rows by checking offsets, bounds and full canonical reconstruction. `wire_equivalent` proves that a complete legacy row with base fee at most 10¹⁷ and its drops counterpart have different encodings yet yield the same schedule with XRPFees enabled.

## Storage connection and limits

`read` looks up the [FeeSettings key](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L268-L273), hashing the two-byte [namespace](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L86-L97) `00 65`. A present payload outside these profiles fails the wire reader. For a successful present read, `read_reserve` recovers the row and schedule and proves that every required-field account's reserve equals the loaded reserve base plus the loaded increment times its owner count.

This is a local setup model. Incoming fees, active rules, hash function, correct storage and successful surrounding ledger setup are assumptions. Failure records no partially mutated state. The proofs do not cover all byte layouts, the separate [SetFee transaction checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/system/Change.cpp#L88-L148), fee voting, network policy or equivalence of the running implementation.

## Native comparison

The [C++ runner](tools/fee_native.py) extracts the fee branch of [Ledger::setup](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L630-L702) verbatim and copies the [gas defaults](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Fees.h#L28-L30). It replaces ledger lookup, field storage, amount accessors, rule flags and the destination schedule with test types. The [Lean runner](tools/FeeFixture.lean) invokes the decoded setup model. The default replay compares both programs with a digest-pinned [6,916-line transcript](evidence/fee-cases.txt).

For a present entry there are eight presence patterns among three legacy fields, 27 assignments of absent, native or non-native to three modern amounts, eight extension field patterns and four combinations of the XRPFees and SmartEscrow flags. Four more cases omit the entire entry. Values include zero, maximum unsigned integers and a negative native reserve. The inherited schedule is fixed. Each of the 211 accepted cases compares all six schedule values. The remaining 6,705 compare rejection only. No inference about partial writes on failure, the reachability of a test state, the full numeric domain or transaction validity follows from these finite comparisons.
