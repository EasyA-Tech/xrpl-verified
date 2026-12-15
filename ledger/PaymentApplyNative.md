# Payment application comparison

The [offline runner](paymentapply-test/paymentapply_native.py) compares [PaymentApply](proofs/PaymentApply.lean) with the complete [Payment::doApply method](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L527-L877) and [RippleCalc wrapper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/RippleCalc.cpp#L22-L113). The [Lean fixture](paymentapply-test/PaymentApplyFixture.lean) and [C++ adapter](paymentapply-test/paymentapply.cpp.in) agreed at `-O0` and `-O2` across **28,636 synthetic cases**. The [log](evidence/paymentapply.log) records case and result hashes, counts and 24 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| Domain cleanup | 960 | Missing domain, owner exemptions, duplicate accounts and failure order |
| Creation | 384 | New and existing destinations, sponsorship, missing source and counter saturation |
| XRP | 6,300 | Reserve, fee payer, exact thresholds, pseudo-accounts, deposit checks and balance changes |
| Route | 3,328 | Paths, default paths, explicit and implicit send maxima, asset types and domain |
| Engine response | 8,640 | Retry conversion, minimum delivery, differing assets, partial output and exceptions |
| Token checks | 192 | Authorization, transfer permission, freeze and deposit |
| Fixed token arithmetic | 7,200 | Required maximum, partial delivery, overflow and 32-bit rates |
| Prior token arithmetic | 1,440 | Supplied cost, divided amount and arithmetic exceptions |
| Token sends | 192 | Error mapping, successful application and delivery reporting |

## What matched

The [preparation model](proofs/ApplyPayment.lean) matched the [cleanup, creation and routing logic](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L527-L620) including 216 domain checks, 1,350 insertions, 36 sponsorship updates and 27,070 existing account updates. The fixture compares projected source and destination rows before the surrounding transaction disposition. It records 22,486 deposit checks across the three routes.

The [path model](proofs/PaymentBranch.lean) exercises the [maximum source calculation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L63-L84), [payment call and return path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L620-L684), [amount comparability](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L90-L110), [amount comparisons](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1055-L1094) and [retry interval](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L679-L683). The comparison records the flow request and the raw sandbox tag. The engine stub received 10,807 requests and raised 4,320 standard exceptions. The outer path sandbox was applied before a subsequent error or throw in 8,476 cases. Applying the outer sandbox here does not establish final ledger commitment.

The [legacy token model](proofs/LegacyMpt.lean) covers the [direct MPT branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L685-L794). It matched 4,534 send attempts and 4,444 applications on successful sends. The fixed branch uses the [release ratio helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/MPTAmount.h#L154-L189). Earlier multiply and divide results are supplied independently, including throws. The [native branch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L796-L877) compares both XRP balances and the destination's password-spent flag. Across all routes 724 cases recorded delivered-amount metadata.

## Source and assumptions

Twelve files are pinned, including [payment flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L104-L107) and the [password-spent flag](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L138). The adapter supplies typed transactions and account projections, reserve observations, rule settings, domain and deposit checks, token permissions, transfer rates, send outcomes and engine replies. Direct XRP and MPT cases use distinct accounts. Legacy token cases use matching amount, maximum and minimum assets. Bounded XRP arithmetic is exact. The token ratio helpers use compiler `__int128` and a cast after the release range check. The path rate calculation checks argument order and uses a supplied packed value.

The raw view is a sandbox identifier. The stubbed token send and flow calls do not enact balance changes. Synthetic states need not satisfy preflight or preclaim. This replay does not establish full equivalence of ledger access, fee processing, credential work, arithmetic outside the adapter, transaction rollback, invariant checks or final persistence.

## Negative controls

Each temporary build changes one check or effect. The runner requires the exact disagreement count.

| Change | Results changed |
|---|---:|
| Bypass domain cleanup | 228 |
| Check the domain owner as a holder | 108 |
| Repeat cleanup when both accounts match | 24 |
| Set the new destination sequence to one | 1,350 |
| Disable account sponsorship | 96 |
| Skip the sponsor counter increment | 36 |
| Ignore path presence in routing | 3,264 |
| Keep tokens on the direct branch regardless of the amendment | 3,453 |
| Retain the destination issuer for an implicit IOU maximum | 3,514 |
| Always enable default paths | 800 |
| Reject delivery exactly equal to the minimum | 8 |
| Leave retry results unchanged | 1,620 |
| Bypass source token authorization | 96 |
| Bypass the holder freeze check | 2 |
| Round the token cost down | 64 |
| Round a partial token delivery up | 362 |
| Permit a zero partial token delivery | 212 |
| Bypass legacy partial adjustment | 276 |
| Skip token delivery metadata | 580 |
| Keep insufficient funds as its own result | 18 |
| Ignore the payer's fee in the required balance | 330 |
| Reject a balance equal to the requirement | 378 |
| Always require XRP deposit preauthorization | 1,740 |
| Leave the destination password flag set | 719 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__uint128_t`.

```sh
python3 paymentapply-test/paymentapply_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
