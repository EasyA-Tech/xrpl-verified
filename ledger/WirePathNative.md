# Binary payment path field comparison

The [offline runner](wirepath-test/wirepath_native.py) compared [PathField](proofs/PathField.lean) with the pinned [path reader](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STPathSet.cpp#L108-L167) and [writer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STPathSet.cpp#L262-L297). The [Lean fixture](wirepath-test/WirePathFixture.lean) and [C++ adapter](wirepath-test/wirepath.cpp.in) agreed on **2,513 byte sequences** at `-O0` and `-O2`. The [log](evidence/wirepath.log) records case and output hashes, counts and 12 negative controls.

| Group | Sequences | Accepted |
|---|---:|---:|
| All 256 first-byte values with matching payloads | 256 | 11 |
| Incomplete single-element fields | 844 | 0 |
| Single elements with zero, one, all-one and patterned identifiers | 224 | 224 |
| Pairs with or without a separator and trailing bytes | 868 | 868 |
| Empty paths, repeated boundaries and longer sequences | 321 | 77 |

## What matched

For 1,180 accepted fields, the comparison checks consumed byte count, remaining suffix, path and element counts, normalized tags and complete reserialized bytes. The Lean fixture separately checks that encoding the raw, unnormalized parse and appending its suffix reconstructs the input. There were 467 multiple-path fields and 434 cases with a nonempty suffix.

The [element constructor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STPathSet.h#L384-L405) drops zero account and issuer identifiers. It preserves a currency or MPT field when the reader requests it. The resulting encoding differed from the input field in 465 cases. The sample includes 91 elements whose reconstructed tag was zero. The original field's acceptance does not imply acceptance or identical decoding of the rewritten field.

## Source and assumptions

The runner pins four files and uses the release [element tags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STPathSet.h#L37-L47), [byte reader](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L372-L382), [fixed-width reader](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Serializer.h#L595-L611), [byte writer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L145-L151) and [raw writer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L98-L104). The adapter substitutes fixed byte arrays, a currency-or-MPT variant, an ordinary vector for each path and binary field metadata. The cached hash is unused and stubbed. Runtime errors produce one rejection result without distinguishing diagnostics or partial consumption.

These cases test one field. Complete transaction parsing, deduplication, path admission and payment execution remain separate. The finite comparison does not prove general C++ equivalence.

## Negative controls

Each temporary build changes one check, constructor or writer. The runner requires the exact disagreement count.

| Change | Results changed |
|---|---:|
| Accept empty paths | 245 |
| End the field at the first path separator | 621 |
| Skip the unknown-bit check | 180 |
| Permit simultaneous currency and MPT bits | 4 |
| Always retain an issuer field | 853 |
| Always retain an account field | 853 |
| Drop a forced zero currency | 25 |
| Omit the MPT identifier | 644 |
| Omit the currency identifier | 644 |
| Shorten every identifier by one byte | 1,173 |
| Emit a terminator between paths | 467 |
| Emit a separator at the end | 1,180 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 wirepath-test/wirepath_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
