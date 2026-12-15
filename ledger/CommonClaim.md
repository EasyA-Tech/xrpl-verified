# Common preclaim for an ordinary XRP payment

[CommonClaim.lean](proofs/CommonClaim.lean) composes the [common stages](CommonStages.md) for a structurally valid [PaymentPacket](PaymentPacket.md), a recognized ordinary transaction, a current-view duplicate indicator and an optional source [AccountRoot](RootCodec.md). The source is the initiator, signer account and fee payer. The packet contains no ticket, delegate, sponsor, AccountTxnID, LastLedgerSequence, multisigners or credentials. The profile excludes batch, pseudo-account and simulation behavior. It assumes base-fee dispatch succeeds and uses the [FeeSettings](FeeSettings.md) schedule.

**Zero means the common checks passed.** The [dispatcher](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L156-L211) still calls Payment-specific preclaim. The proof starts after successful preflight for the effective rules and leaves [re-running preflight and exception handling](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L423-L480) outside the ordinary decision.

## First matching outcome

`missing_source`, `direct_order` and `open_order` prove this order for valid packet inputs and a valid row whenever present. Each result in the table is exercised by `sample_codes` on synthetic inputs with a dummy signature and supplied signer identities.

| Condition, in order | Closed view | Open view |
| --- | --- | --- |
| No source | terNO_ACCOUNT −96 | Same |
| Transaction sequence above the source sequence | terPRE_SEQ −92 | Same |
| Transaction sequence below the source sequence | tefPAST_SEQ −190 | Same |
| Transaction ID already in the view | tefALREADY −198 | Same |
| Derived signer differs from source | tefBAD_AUTH −196 | Same |
| Master key disabled | tefMASTER_DISABLED −188 | Same |
| Fee below the computed load minimum | Check skipped | telINSUF_FEE_P −394 |
| Positive balance below the stated fee | tecINSUFF_FEE 136 | terINSUF_FEE_B −97 |
| Zero balance below the stated fee | terINSUF_FEE_B −97 | Same |
| Remaining cases | tesSUCCESS 0 | Same |

The [sequence proxy](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L203-L218) keeps zero as an ordinary sequence if TicketSequence is absent. `zero_sequence` covers equal zero sequences. `wraps_separate` distinguishes equality at the maximum UInt32 value from the separate no-wrap premise for [the later increment](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L864-L879). The proofs make no claim about which account sequences are historically reachable.

[checkFee](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L577-L680) checks a minimum only in an open ledger. `closed_independent` shows changing the fee schedule cannot affect this common closed decision. The reserve still matters during payment processing. `open_success` proves successful open preclaim requires common closed success and meeting the minimum. `open_no_tec` excludes a positive open result. [LoadCharge](LoadCharge.md) covers threshold calculation and overflow. `direct_likely` proves the release fee-claim indicator for these results is true exactly for success or for 136 with retry disabled.

## Stored inputs and effects

* `stored` reads the source from the stored account tree and uses the transaction ID from [TxMap](TxMap.md). The transaction collection must represent the current view. [OpenView::txExists](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/OpenView.cpp#L220-L232) queries its own collection without the fallback used by txRead. `seen_iff` proves agreement with ID membership for a built transaction tree. `fresh_prefix` gives absence from a prefix with distinct full-list IDs. `unexpected_duplicate` reduces membership for a previously unseen packet to equal hashes of unequal preimages. This argument uses the encoded packet for both paid and fee-only receipts.
* The source key function, signer derivation and hash are parameters. Interpreting these checks on a release view requires the right nonzero keys, correct identities, complete lookups and matching record formats. A failed restricted decode cannot distinguish absence from an out-of-profile row. `stored_success` and `stored_pre` require a successful account read. Names and agreement with projected balances are among the additional [snapshot premises](StoredPolicy.md).
* `pre_iff` connects successful common preclaim on an unseen packet to StoredPolicy.Pre with the signature, sequence-width, tag and fee-cap conditions. `application_iff` proves when the [projected payment](Pipeline.md) succeeds, including the schedule's reserve formula, deposit approval and budget. It assumes an invertible projected codec, a canonical projected tree and the stored snapshot. The signature decision remains an external input.
* `direct_shortfall` characterizes code 136. Given the same projected source, supply bounds, signature acceptance and non-wrapping increment, `shortfall_reset` constructs a [fee-only reset](FeeOnly.md) whose charge equals the old balance, whose new balance is zero and whose sequence advances once. Supply falls by that exact charge. The construction assumes a same-snapshot ordinary reset. [Application dispatch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L494-L528), [fail-hard and retry flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1717-L1768), [reset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1398-L1475), intervening writes, later checks and metadata determine whether the effect enters a ledger. The construction leaves the existing set of accepted metadata labels unchanged.

These are proofs about the stated model. They do not establish executable equivalence or inclusion of any specific transaction.


See [the fee-shortfall extension](ClaimLabels.md) for code 136 metadata and transaction inclusion. That extension has its own label predicate.
