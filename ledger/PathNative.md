# Payment path construction

The [runner](path-test/path_native.py) compared [RouteBuild](proofs/RouteBuild.lean) against the pinned payment path code. Across **14,664 synthetic inputs**, the [Lean fixture](path-test/PathFixture.lean) and [C++ adapter](path-test/path.cpp.in) produced identical outputs at `-O0` and `-O2`. The [recorded results](evidence/path.log) include input and output hashes, counts by result code and negative controls.

| Method | Inputs | Successful | Compared observations |
|---|---:|---:|---|
| [toStep](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/PaySteps.cpp#L57-L167) | 2,688 | 2,268 | Return code, choice of XRP, MPT, direct or book step, account orientation and assets |
| [toStrand](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/PaySteps.cpp#L169-L571) | 10,248 | 3,571 | Return code and the entire ordered sequence of steps after normalization and consistency checks |
| [toStrands](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/PaySteps.cpp#L573-L684) | 1,728 | 479 | Return code, exception status, accepted strands, step order and duplicate suppression |

The comparison observes each constructed step's type and fields. For XRP it records the account and whether this is the last step. For an MPT it records both accounts plus the sequence and issuer. For a direct step it records the pair of accounts and the currency. For a book it records both assets. Across direct step queries and all returned strands there were 8,292 book steps, 5,618 direct steps, 2,493 MPT steps and 2,170 XRP steps. No tested collection returned success with an empty strand or triggered the associated exception.

## Cases and boundaries

* Single-step cases vary first and last position, accounts, offers and six current assets. The path tests include reserved and zero endpoints, implied source and destination issuers, explicit offers that change only the issuer, account and currency restrictions around an MPT, and sequences mixing accounts and offers.
* Input groups include 3,960 endpoint checks, 1,944 individual path elements, 2,352 adjacent pairs, 1,512 conversion paths and 480 factory decisions. The 1,728 collection cases include default paths, repeated paths, hard errors, recoverable errors, failure precedence and empty input.
* Eight synthetic factory policies supply success or a code based on default-path status, position, prior length or requested step type. One policy makes the default fail and chooses distinct errors by the next step's type. This exercises the release's distinction between [malformed and other failures](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L667-L671) using [release codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383).
* Each MPT identifier is a sequence and issuer pair in C++ and a natural number with the issuer in the low 160 bits in Lean. The two adapters agree on these inputs. This projection does not test binary path serialization or unknown node flags. The optional-account constructor preserves a present zero account for an implied XRP endpoint.

## Release correspondence

The runner checks nine source file digests. It extracts the path methods and [context constructor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/PaySteps.cpp#L686-L722) unchanged. It also uses the [context fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L576-L632), [strand equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L324-L335), [path element representation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STPathSet.h#L24-L121), [constructors and getters](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STPathSet.h#L341-L511), [path assets](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/PathAsset.h#L19-L122), [visitor helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Concepts.h#L39-L84), [asset equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Asset.h#L229-L245), [issue equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Issue.h#L78-L82) and [issue consistency](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Issue.cpp#L65-L69).

Account and currency values use small integer identifiers. Element hash values are inert because the extracted code does not query them. The fixture supplies typed paths directly, including malformed combinations, and bypasses the wire parser and prior path-set deduplication. Step equality compares the recorded fields. The backing seen sets only support reservation in this adapter. The factories return synthetic results and do not perform ledger checks. Logging, assertions and unreachable reports are inert so fallback returns can be tested. This evidence is limited to path control flow and step descriptors. It does not establish complete validator equivalence or successful payment execution.

## Negative controls

Each temporary build changes one decision. The runner checks its exact number of differing outputs.

| Change | Results changed |
|---|---:|
| Disable the initial XRP endpoint | 1,027 |
| Disable the final XRP endpoint | 1,095 |
| Allow an XRP to XRP book | 316 |
| Replace the explicit offer issuer | 3,134 |
| Reverse direct-step accounts | 3,117 |
| Allow the reserved source account | 168 |
| Remove the MPT adjacency restriction | 55 |
| Ignore mismatched MPT issuers | 66 |
| Skip the implied send issuer | 3,512 |
| Ignore issuer-only crossings | 110 |
| Skip the final destination | 4,230 |
| Skip the implied step after an offer | 515 |
| Bypass final strand checks | 514 |
| Keep duplicate strands | 227 |
| Continue after a malformed explicit path | 243 |
| Abort on every default failure | 205 |
| Discard the final failure code | 309 |

## Replay

Run the following from the package root with Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 path-test/path_native.py
```

The runner checks the packaged archive and compiles the imported proof modules with zero trust and warnings treated as errors. Use `--release /path/to/rippled` to read a local checkout or `--lean-path /path/to/modules` to use existing compiled imports. The options `--lean` and `--cxx` select executables.
