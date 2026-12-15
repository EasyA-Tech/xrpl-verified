# RippleCalc comparison

The [offline runner](ripplecalc-test/ripplecalc_native.py) compares [RippleCalculate](proofs/RippleCalculate.lean) with the [release wrapper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/RippleCalc.cpp#L22-L113). The [Lean fixture](ripplecalc-test/RippleCalcFixture.lean) and [C++ adapter](ripplecalc-test/ripplecalc.cpp.in) agreed for **20,073 synthetic cases** at `-O0` and `-O2`. The [log](evidence/ripplecalc.log) includes case and output hashes, outcome counts and 12 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| Assets | 4,800 | XRP, IOU currency and issuer, MPT sequence and issuer, sign and source |
| Options | 12,393 | Absent input, all Boolean combinations, paths, domain and quality |
| Results | 2,880 | Success, partial, dry, retry and thrown exception, actual amounts and removable offers |

## What matched

The fixture compares every [flow argument](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/RippleCalc.cpp#L57-L93) represented by [FlowInterface.Packet](proofs/FlowInterface.lean), including path elements and the presence of optional zero values. A missing options object enables default paths and disables partial payment. The wrapper set a quality threshold in 3,864 cases and omitted the explicit maximum in 534. Omission requires a negative maximum with the same token as the destination and a maximum issuer equal to the source. The [token comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L285-L305) uses currency alone for issued currencies and the full issuance identifier for MPT.

The [result path](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/RippleCalc.cpp#L95-L112) applied the child sandbox to its immediate parent on all 19,497 ordinary returns, including error codes. In the 576 exceptions the wrapper returned `tecINTERNAL` with default output fields and did not apply the child. The stub assigns a different child state before returning or throwing so the comparison can distinguish both branches. This is a sandbox-local observation. Transaction rollback is decided separately.

## Source and assumptions

The runner pins seven files. It includes the release [input and output types](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/RippleCalc.h#L29-L112), [crossing mode](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L41), [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383), [amount pair](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L27-L69) and [quality constructor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Quality.cpp#L21-L23). The adapter uses typed amount fields, small identifier tags, ordered sets and integer sandbox identifiers. It checks the order of the operands passed to `getRate` and supplies its result. The flow engine receives the full request and returns an observation or throws a standard exception. The tested responses need not be reachable engine states. The comparison excludes packed rate arithmetic, engine behavior, nonstandard exceptions and ledger persistence.

## Negative controls

Each temporary build changes one check, argument or publication decision. The runner requires the exact disagreement count.

| Change | Results changed |
|---|---:|
| Disable default paths when options are absent | 1,689 |
| Invert the supplied partial-payment flag | 18,384 |
| Compute a quality for zero maximum | 3,864 |
| Exchange the quality ratio operands | 3,864 |
| Allow a zero maximum to be implicit | 534 |
| Ignore the maximum's issuer | 784 |
| Compare issuers for issued currencies | 469 |
| Compare only MPT issuers | 50 |
| Enable offer crossing | 20,073 |
| Drop the domain | 15,942 |
| Translate exceptions to a dry-path result | 576 |
| Apply the child only on success | 14,121 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 ripplecalc-test/ripplecalc_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
