# Preserving stored ledger history across payment blocks

[PayWindows.preserve](proofs/PayWindows.lean) proves that any successful [PayPath.run](proofs/PayPath.lean) preserves the required LedgerHashes rows and that the resulting tree passes the next [history load](proofs/HistoryPayment.lean). The trace may contain any finite number of the modeled one-payment blocks within the 32-bit height range. A zero-length trace is included. The theorem does not assume that the loader succeeds again at the final tree.

The result uses the release order of [transaction effects followed by history maintenance](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/ledger/detail/BuildLedger.cpp#L72-L83) and the [recent and page keys](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L246-L259). A parent at height `n` contributes its digest to the child at height `n + 1`. The two relevant frequencies are distinct. Every parent updates the [recent row](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L940-L969). A parent divisible by 256 also appends one sample to the [historical page](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L904-L938) indexed by `n / 65,536`, using integer division.

## Exact conditions for the next read

[PayWindow.reload_iff](proofs/PayWindow.lean) starts with a single [PayBlock.Certified](proofs/PayBlock.lean) transition. Let `q = n + 1` be the child height. The theorem characterizes the load that the child would supply for its next payment. It requires no premise about correctness of earlier hashes.

| Child height | Necessary and sufficient condition for the child’s history load |
| --- | --- |
| Not divisible by 256 | The new recent row suffices. |
| Divisible by 256 | The page key differs from the recent key. At that page key in the **parent** tree, the row is absent or valid with at most `(q / 256) % 256` hashes and last height `q − 256`. |
| Divisible by 65,536 | The page key differs from the recent key and the page must be absent in the parent tree. A stored valid row cannot have zero hashes. |

The last line is the `rollover` specialization. At child 65,536, for example, the loader checks that page 1 is absent. Building child 65,537 then inserts page 1 with parent 65,536 as its first entry. A malformed page fails the page test. On a mid-page step, absence can pass the loader even though earlier samples would be missing.

The proof transfers the page test from child to parent in both directions. A certified transaction writes only ordinary AccountRoots in addition to the scheduled history edits. Absent keys and valid LedgerHashes rows cannot decode as one of the touched AccountRoots. The `stored_frame` lemma uses that distinction on either side of the transition.

## Inductive conditions

* [PayWindow.Window](proofs/PayWindow.lean) requires the exact recent vector, the complete page needed at the next sample within range, and absence of future unopened pages. Its `Pending` predicate selects the next positive multiple of 256 and all future positive multiples of 65,536 within the representable range. `first` establishes this condition at ledger one from absent rows. `loaded` derives the loader premises. `advance` preserves them through the actual stored writes. The first page has 255 positive samples, later full pages have 256.
* [PayArchive.Archive](proofs/PayArchive.lean) separately requires the correct hash for every earlier positive sampled height. It holds trivially at ledger one. The induction either recomputes the page that received the new parent hash or preserves the old bytes. `Latest` proves that the stored last height is the greatest earlier sample in that page.
* [PayWindows.windows](proofs/PayWindows.lean) and `reload` work without the extra archive premise. `extend` updates the reference function with the digest of each actual parent header. `past` preserves older values. `remembered` identifies the resulting value for each parent in the trace. Applying the result to any trace prefix gives reloading at every boundary.

The `recent` and `sampled` theorems recover actual parent digests using the final state root and the tree’s generated proof paths. The proof reads the stored row through [SkipCodec](proofs/SkipCodec.lean). It uses the [release lookup arithmetic](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L381-L434) and [reverse indexing](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/entries/LedgerHashesEntry.h#L35-L58). Recent offsets are `final height − target − 1` for distances up to 256. Sampled offsets are `(page last − target) / 256`, even after the active page has changed.

## Assumptions and limits

The end-to-end result takes a canonical starting tree, the [PayPath](proofs/PayPath.lean) account-key separation condition, initial window and archive conditions, and `PayWindow.Spaces`. The latter distinguishes recent from historical keys and different page numbers from one another. `PayArchive.collision` reduces a failure of this last condition to two distinct skip-list inputs with equal SHA-512 first halves. This does not prove collision resistance. Correctness of preexisting history relative to an external chain remains an assumption when starting above ledger one.

The proofs concern the specified LedgerHashes encoding, Payment branch and closed-block model. A successful future history load says nothing about the admissibility of its next packet or the availability of a representable successor height. Natural-number indexing leaves the release’s signed conversions and the full lookup dispatcher outside the proof. No result here establishes durable storage, distributed finality or authenticity of an external chain.

