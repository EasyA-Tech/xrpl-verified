# Asset dispatch and publication of payment results

The [offline comparison](dispatch-test/dispatch_native.py) runs the release [payment dispatcher and finishFlow](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/Flow.cpp#L22-L148) against [FlowInterface](proofs/FlowInterface.lean). The [Lean fixture](dispatch-test/DispatchFixture.lean) and [C++ adapter](dispatch-test/dispatch.cpp.in) matched on **16,266 synthetic cases** at each of `-O0` and `-O2`. The [log](evidence/dispatch.log) records the two stream hashes, status counts and 16 negative controls.

## What was checked

1. The arguments passed into path construction include the initial sandbox identifier, source and destination, delivery asset, optional quality and send asset, full path elements, default-path and fee flags, crossing mode, initial AMM source and multi-path flag, and optional domain. Of the inputs, 14,067 supplied a send maximum and 2,199 used an implicit source. For an issued currency without a send maximum, the payment source supplies the implicit issuer.
2. Construction failed on 810 inputs. Each returned the supplied failure immediately, with default zero amounts, the original sandbox identifier and no published removals. The other 15,456 inputs reached the engine with 2,640 empty, 4,080 singleton and 8,736 multi-strand collections. The adapter checks the exact slot sequence and the two selected template tags. It also checks the recalculated AMM flag, delivery coefficient and exponent, partial-payment flag, crossing mode, limit and optional send amount.
3. The final comparison includes the result code, each returned asset and its magnitude, sign and exponent, the surviving sandbox identifier, and the entire sorted set of published removals. The sandbox was applied in 10,920 cases. There were 4,176 failure results that published removals, with a total of 7,992 keys. Cases include empty, singleton and two-key sets.

### Engine invocations

The nine combinations of XRP, issued currency and multi-purpose token (MPT) are identified by digits 0, 1 and 2 in the log.

| Input type | XRP output | Issued currency output | MPT output |
|---|---:|---:|---:|
| XRP | 1,248 | 1,152 | 1,152 |
| Issued currency | 1,152 | 2,784 | 2,016 |
| MPT | 1,152 | 2,016 | 2,784 |

### Input groups

| Group | Cases | Distinctions |
|---|---:|---|
| Source and destination | 10,560 | Implicit and explicit assets, issuer choice, crossing types, strand counts, negative and positive send maxima |
| Path arguments | 3,456 | Account, currency, issuer and MPT elements, path flags, quality and domain |
| Construction failures | 810 | 270 each for malformed path, path loop and missing issuer |
| Publication | 1,440 | Four engine outcomes, zero, positive and signed amounts and varying removal sets |

## Release correspondence and limits

The runner checks nine file digests. The extracted methods use the release [amount type tags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L23-L30), [asset construction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L51-L75), [asset visitor and native test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L111-L130), [visitor combination](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Concepts.h#L39-L84) and [type selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L214-L227). They also use the [XRP issue](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Issue.h#L107-L112), [issue equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Issue.h#L78-L82), [native check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Issue.cpp#L53-L57), [crossing enum](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L41), [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383) and [output type](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/RippleCalc.h#L41-L72).

The fixture executes the release [typed delivery getter](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AmountConversions.h#L251-L276) and the asset-specific [issued currency](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AmountConversions.h#L22-L29), [XRP](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AmountConversions.h#L37-L50) and [MPT](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AmountConversions.h#L58-L63) output conversions. Underlying amount classes use transparent field storage. Issued currency inputs use a zero or a 16-digit magnitude and an explicit exponent. Synthetic negative engine amounts isolate sign handling. This checks tagging and dispatch with supplied quantities. It does not establish normalization, decimal arithmetic or network reachability of those quantities.

The adapter supplies the result of constructing strands and the returned engine status, quantities, sandbox and removal candidates. It can supply a sandbox and removals together to check which field survives each status. A successful response always supplies a sandbox. The [multi-strand replay](FlowNative.md) checks engine decisions separately. Neither fixture runs a live ledger or proves equivalence of the complete C++ payment implementation.

## Negative controls

Each temporary build changes one operation in the extracted code. The runner checks the exact count of differences.

| Change | Results changed |
|---|---:|
| Use the delivery asset in place of the explicit source | 10,944 |
| Infer the destination as issuer | 768 |
| Replace the implicit MPT with XRP | 768 |
| Use the delivery asset in the send-asset query | 11,484 |
| Initialize the AMM context from the destination | 16,266 |
| Invert default path selection | 16,266 |
| Invert the transfer fee flag | 16,266 |
| Drop the domain | 3,978 |
| Replace every construction failure with a dry error | 810 |
| Treat a single strand as multiple | 4,080 |
| Invert partial payment | 15,456 |
| Drop the quality limit from the engine call | 3,168 |
| Skip applying the successful sandbox | 10,920 |
| Suppress removal publication | 4,176 |
| Suppress the issued currency sign | 288 |
| Set every issued currency exponent to zero | 9,120 |

## Replay

Use the following from the package root with Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 dispatch-test/dispatch_native.py
```

By default the runner checks the packaged source archive and compiles the necessary proof imports with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
