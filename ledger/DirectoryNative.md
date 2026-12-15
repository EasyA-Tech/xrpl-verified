# Replaying directory operations against the C++ release

The [runner](directory-test/directory_native.py) obtained identical results from the [Lean directory model](proofs/DirectoryChain.lean) and the extracted C++ methods for **15,759 operations across 13,487 synthetic traces**, at both `-O0` and `-O2`. Of those traces, 48 contain multiple operations. The [report](evidence/directory.log) records input and result digests, branch counts and control results. Counts refer to the same inputs at each optimization level.

## Method

The runner checks SHA-256 digests before copying the [directory helpers and public methods](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyView.cpp#L25-L393), [book append wrapper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/ApplyView.h#L352-L370), [owner insert wrapper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/ApplyView.h#L392-L399) and [directory limits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L61-L68) into the [C++ adapter](directory-test/directory.cpp.in). The adapter starts with a map of pages, explicitly sets up their incoming links and lets the release methods mutate them. The [Lean fixture](directory-test/DirectoryFixture.lean) instead starts with an ordered list of page numbers and derives the links using `DirectoryChain.read`.

Every operation contributes its return status, allocated page if applicable and the complete list of surviving pages to the comparison. Each page includes both link fields and its ordered indexes. The runner also checks capacity, occupancy of nonroot pages, uniqueness within each page, reciprocal links and unchanged state on rejection.

| Operation | Recorded outcomes |
|---|---|
| Owner insert | 24 roots created, 368 child pages created, 2,304 existing pages updated, 352 duplicate exceptions, 128 full |
| Book append | 24 roots created, 368 child pages created, 2,304 existing pages updated, 352 duplicate exceptions, 128 full |
| Remove | 2,976 misses, 6,033 successes retaining all pages, 171 child unlinks with the root retained, 16 successes dropping the root |
| Delete empty directory | 170 false, 9 true with the root erased, 32 true with the root retained |

Inputs include every root occupancy from zero through 32, unsorted owner pages, numeric gaps and the boundaries of both the old 262144-page rule and the 64-bit page number range. Multi-step traces include growing three pages from an absent directory, unlinking an interior page, clearing the root in two different orders, reusing a tail identifier and switching the allocation limit rule. Some single-step insertions use an index already present on another page. They exercise the selected-page check only and do not assume global uniqueness.

## Negative controls

Each control changes one operation in a temporary copy and compares the 13,439 single-step traces. This avoids carrying deliberately altered links into a subsequent step.

| Change | Traces with different output |
|---|---:|
| Permit insertion into a page already holding 32 indexes | 896 |
| Admit new page 262144 under the old rule | 48 |
| Reject the maximum representable page number | 48 |
| Swap sorting and append | 2,992 |
| Zero the new child’s predecessor | 624 |
| Leave the deleted child as its successor’s predecessor | 119 |
| Invert the root retention test during root removal | 2 |
| Return false at the final success of empty directory deletion | 9 |

## Replay

From the package root, use Python 3.10 or later, Lean 4.19.0 and a C++23 compiler.

~~~sh
python3 -B directory-test/directory_native.py
~~~

The runner reads the packaged source archive and rebuilds the required Lean modules in temporary storage. Alternatives include a local source tree with `--release`, an existing compiled import path with `--lean-path`, and explicit `--lean` or `--cxx` executables.

The C++ adapter uses numeric identifiers up to 64 bits, tests one directory per trace and treats the description callback as a no-op. It maps the exact double-insertion exception to a separate status. It excludes malformed links, missing linked nodes, empty nonroot legacy tails, malformed directory types, hashed keylets and persistent storage. Shared pointers supply in-memory updates. These finite comparisons exercise the release branches on selected inputs. General preservation results and their assumptions are in [the chain proof guide](DirectoryChain.md).
