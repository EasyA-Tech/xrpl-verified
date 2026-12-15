# Selecting and filtering offers in the release code

The [offline runner](stream-test/stream_native.py) compares the pinned [BookTip](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/BookTip.cpp#L13-L65) and [OfferStream](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/OfferStream.cpp#L45-L499) methods with the [Lean fixture](stream-test/StreamFixture.lean). At both `-O0` and `-O2`, all **7,563 synthetic cases** matched. The [report](evidence/stream.log) records the deterministic input and output hashes, grouped counts and results of twelve negative controls.

## Book order

The direct [BookTip.step](proofs/BookTip.lean) comparison spans **529 histories and 2,659 calls**. It checks the search result, containing page, index, entry presence, quality, previous offer deletion and ordered roots tried on each call. The C++ driver uses the [BookTip class](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/BookTip.h#L19-L68), [dirFirst](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/DirectoryHelpers.cpp#L18-L27), [directory traversal](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/DirectoryHelpers.h#L20-L95) and [quality range and extraction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L200-L218).

The fixture uses a synthetic book base of `2^64` and supplies a strict successor operation on sorted 256-bit keys. The [open interval](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/ReadView.h#L147-L155) excludes a root at quality zero and the first key of the next book. The cases include a maximum 64-bit quality, empty and absent directories, page chains with a child, repeated offers at the same quality and missing ledger entries. Of 1,790 successful selections, 895 pointed into a child page. The quality always came from the root.

Advancing an existing entry requests its deletion. The caller can then revisit the same root for the next offer at that quality. When a missing reference stays on a page, another raw step can encounter it again. The stream caller separately erases that reference.

## Stream decisions

The other **7,034 cases** compare one call of the release stream step with [Stream.run](proofs/Stream.lean). The C++ implementation walks the synthetic book with its own extracted BookTip. The Lean stream receives the corresponding ordered observations directly from the shared case data. A separate set of histories checks the Lean cursor. The comparison covers every template combination of XRP, IOU and MPT in the release instantiations.

| Group | Cases | Coverage |
|---|---:|---|
| Budget | 169 | Empty book, prior step count, exact limit and missing entries |
| Book | 32 | Issuer presence on each side and XRP exemption |
| Domain | 384 | Matching, missing and conflicting domain IDs, membership, expiration and deep freeze |
| LP token | 576 | Both sides, unavailable pool information, non-LP currency, positive and negative authorization |
| Funds | 1,750 | Nonpositive offers, issuer exceptions, MPT capacity, holdings in the active and cancellation views |
| Small amounts | 3,780 | Minimum positive amounts, clipping, overflow, effective quality above, below or at the book quality |
| Priority | 343 | Multiple skip reasons in one directory followed by a worse quality |

The comparison includes the [step counter and first raw quality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/OfferStream.h#L40-L164), outcome, and the selected index, owner, quantities, quality and funds where applicable. It also checks the sorted set of permanent removal candidates, the sequence of existing offers deleted on advancement, and missing-reference edits in each view.

* The stream selected an offer 6,659 times. In 3,053 of those cases the selected quality differed from the first raw quality. In 48 cases the stream captured the first raw quality and stopped without increasing an already exhausted counter.
* The method stopped without an offer 221 times. A domain mismatch produced 16 `tecINTERNAL` exceptions. A further 138 cases exercised an overflow that propagated under the simulated legacy rules. The fixture marks that propagation with −1.
* Across the stream calls the method marked 3,129 permanent removal candidates, deleted 3,666 previously examined entries during advancement, and removed 257 missing references in each view. The permanent set and ordinary advancement deletes can overlap. The former identifies offers to remove even if the strand is abandoned.

## What the adapter supplies

The [adapter](stream-test/stream.cpp.in) extracts from ten files whose SHA-256 hashes it checks before compilation. It includes the [offer constructor](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/Offer.h#L179-L189), [amount emptiness check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L27-L67), [quality comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Quality.h#L232-L241) and [status constants](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383). Assertions use release-style disabled bodies. A sorted set supplies the permanent-removal collection, and a small byte reader implements big-endian loading. The report uses 0 for XRP, 1 for IOU and 2 for MPT in its input-output pair labels.

* The synthetic views supply a book base, root keys, page mapping, offer fields and successful deletion of existing entries. Empty pages remain available to the search. Primary and cancellation pages initially agree. The missing-entry comparison covers successful edits to those pages. These cases do not cover an absent or divergent cancellation page.
* Issuer presence, deep freeze, LP lookup and authorization, domain membership, account holdings and MPT issuance capacity are observations. The actual stream determines when to consult them and how to classify self-funded offers, unchanged holdings and changed holdings.
* XRP and MPT quantities use integer units. One IOU unit represents `10^-81`, with a common scale for comparison. The fixture supplies strict clipping and effective quality outcomes, including an overflow option. The C++ method decides whether clipping applies and how its outcome affects removal.
* These are finite comparisons under supplied observations. The cases include combinations normally excluded before an offer reaches a book. They do not establish reachability, correctness of ledger key generation, general decimal arithmetic, authorization computation, all directory mutations, transaction commitment or the path engine's routing decisions.

## Negative controls

Each temporary C++ variant changes one operation. The comparison checks that the recorded number of rows differs from Lean.

| Change | Rows changed |
|---|---:|
| Skip revisiting the same directory | 758 |
| Allow an extra step at the limit | 132 |
| Overwrite the raw quality on every step | 3,205 |
| Skip missing-reference removal in the cancellation view | 219 |
| Exclude equality from the expiration test | 177 |
| Skip LP authorization | 99 |
| Disable domain identity checking | 16 |
| Require membership for hybrid offers in an open book | 8 |
| Give a self-issued IOU offer zero funds | 795 |
| Treat all holdings as unchanged | 519 |
| Reverse the effective-quality comparison | 524 |
| Propagate every clipping overflow | 138 |

## Replay

From the package root, use Python 3.10+, Lean 4.19.0 and a C++23 compiler with `std::expected`.

```sh
python3 stream-test/stream_native.py
```

The command reads the packaged archive and compiles the required proof imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for the pinned checkout or `--lean-path /path/to/compiled/modules` to reuse imports. The `--lean` and `--cxx` options select executables.
