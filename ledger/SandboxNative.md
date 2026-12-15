# Payment sandbox comparison

The [offline runner](sandbox-test/sandbox_native.py) compares [Sandbox](proofs/Sandbox.lean) against the release [payment sandbox and deferred-credit tables](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/PaymentSandbox.h#L22-L251). The [Lean fixture](sandbox-test/SandboxFixture.lean) and [C++ adapter](sandbox-test/sandbox.cpp.in) agreed at `-O0` and `-O2` on **16,845 event sequences**, covering 19,059 child-to-parent merges and 35,904 observations. The [log](evidence/sandbox.log) includes case and output hashes, counts and 19 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| IOU and XRP | 2,592 | Both account orders, signed original balances, repeated debits and the XRP clamp |
| MPT | 9,216 | Issuance, redemption, holders, issuer self-debits, shared identifiers and separate sequences |
| Owner counts | 3,072 | Sponsorship, saturation, equal-count ordering, repeated changes and merges |
| Mixed | 1,875 | Four nested layers with IOU, token, owner or empty changes and unrelated keys |
| Bounds | 90 | Holder and issuer quantities through 2⁶³−1 with representable intermediate totals |

## What matched

The replay loads [IOU credits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L26-L84), [token credits and self-debits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L86-L171) and [owner changes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L173-L192) through the [sandbox hooks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L407-L448). It also feeds the same events to a separate deferred-credit table. For each state it compares the [stored adjustments](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L195-L227) at the queried keys as well as [usable balances and owner counts](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L283-L405) across the stack. It then [applies the child](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L457-L463) to its parent, [merges the separate tables](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/PaymentSandbox.cpp#L229-L279) and repeats the observations until only the outermost layer remains.

The IOU queries run in both directions. MPT observations include both queried accounts, the issuer and issuer self-issue. Ordinary issuer and self-issue availability differed in 19,072 observations. The self-issue branch subtracts self-debits from the oldest recorded balance. Ordinary issuer availability considers the current balance, the lowest original balance and issuer credits. In 3,264 sequences at least one observed balance or owner count changed between the initial stack and the final merged table. In particular, separate layers may record different initial balances, while a merged key retains the parent's original balance.

## Assumptions

Three files are pinned, including the release [effective owner count and comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/OwnerCounts.h#L33-L68). The adapter uses exact signed units at a common scale per currency. IOU additions and subtractions are representable, MPT debit sums fit a signed 64-bit integer and owner fields are unsigned 32-bit values. The supplied original balances and event combinations need not come from legal transaction histories.

The sandbox's ledger-item apply operation is inert in this replay. The test observes deferred-credit and owner behavior only. It does not exercise decimal rounding, raw ledger writes, XRP destruction, production account hooks or persistence. A finite comparison leaves general C++ equivalence open.

## Negative controls

Each temporary build changes a single update, check or merge. The runner requires the exact disagreement count.

| Change | Results changed |
|---|---:|
| Keep the caller order for the reversed IOU key | 2,884 |
| Store an unsigned-direction starting balance for the higher account | 2,385 |
| Overwrite repeated low-account debits | 288 |
| Ignore the previous owner count | 2,032 |
| Ignore sponsored owners | 208 |
| Reverse the sponsored-count tiebreak | 2,093 |
| Ignore the smallest intermediate IOU balance | 1,340 |
| Skip the XRP clamp | 1,116 |
| Overwrite repeated issuer credits | 972 |
| Overwrite repeated holder debits | 270 |
| Overwrite repeated self-debits | 672 |
| Use self-debits for ordinary issuer availability | 3,860 |
| Use ordinary credits for self-issue availability | 8,162 |
| Skip higher-account debit accumulation on merge | 1,202 |
| Skip issuer credit accumulation on merge | 2,514 |
| Skip existing holder debit accumulation on merge | 1,442 |
| Skip self-debit accumulation on merge | 2,550 |
| Replace the parent owner count unconditionally | 711 |
| Skip applying the child deferred-credit table | 5,620 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 sandbox-test/sandbox_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
