# NFT pages and issuer counters

The [protocol tuple](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/invariants/InvariantCheck.h#L456-L471) in XRPLF/rippled 3.5.0 places `ValidNFTokenPage` and `NFTokenCountTracking` at positions 13 and 14. These proofs characterize the normally returning decisions on keyed, decoded observations.

## Interfaces

| Call | Equivalent condition |
| --- | --- |
| `NFTPage.check r rows` | `NFTPage.check_iff` gives `∀ x ∈ rows, NFTPage.Good r x`. |
| `NFTCounts.check tx rc rows` | `NFTCounts.check_iff` gives `NFTCounts.Valid tx rc rows` on the four unsigned totals. |

Each `NFTPage.Row` is a `SHAMap.Key × InvariantCleanup.Event × NFTPage.Fields`. The event supplies the before and terminal type tags and deletion bit. Extra fields contain the prior and terminal pages and the two pairs of issuer counters. The relevant types are [NFTokenPage, 80](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L89-L95) and [AccountRoot, 97](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/ledger_entries.macro#L129-L149). Each [token object](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/InnerObjectFormats.cpp#L43-L48) has a required ID and an optional URI. An erase retains the terminal object for visiting, as in [ApplyStateTable::visit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/ApplyStateTable.cpp#L83-L109).

## Page keys and local acceptance

[NFTLayout.lean](proofs/NFTLayout.lean) reads the ledger key's 32 bytes most significant first. `key_order` compares by the [first differing byte](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/base_uint.h#L591-L608) and `key_bytes` splits at byte 20. `page_bits`, `account_bits` and `masked_owner` prove that the [release mask](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/nftPageMask.h#L9-L12) separates the low 96-bit suffix from the upper 160-bit owner field. For a token ID, only the suffix is used for its placement. The upper bits of the token ID do not identify the page owner.

[NFTPage.lean](proofs/NFTPage.lean) accumulates [seven flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/invariants/NFTInvariant.h#L25-L39) and models the [finalizer's first reported error](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/NFTInvariant.cpp#L129-L182). `pass_merge` and `accumulated` give the fold law. The [entry gate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/NFTInvariant.cpp#L28-L62) skips a pair if either present side has another type. Otherwise it checks the terminal page and every present prior page. `valid_iff` characterizes a single page by four groups of conditions.

* Every present previous or next key has the same owner bits and lies strictly below or above this key respectively.
* Every token suffix belongs to the half-open interval from the preceding key's suffix, or zero if absent, up to the current suffix. A present URI must have at least one byte.
* [compareTokens](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/NFTokenHelpers.cpp#L215-L227) orders by suffix first and full ID on a tie. The [loop](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/NFTInvariant.cpp#L63-L93) starts with the lower limit as a zero-extended word. Thus a token at the lower suffix still has to beat that word. `seeded_iff` makes the tie case explicit. `ascending_iff` lifts adjacent comparisons to strict pairwise order. `unique_ids` excludes repeated IDs, while equal suffixes alone are permitted.
* Both images have at most [32 tokens](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L70-L75). Only a deletion permits an empty image. The callback's deletion bit applies to both checks.

The [two transition flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/NFTInvariant.cpp#L96-L125) affect the verdict only with `fixNFTokenPageLinks`. `final_erasure` rules out deleting an all-ones final suffix with a previous link. `retain_next` proves that, on a checked non-deleting update, an existing forward link must remain present. Its destination may change. The other five checks apply independently of the amendment.

## What follows across pages

The finalizer never fetches the named neighbors. [NFTChain.lean](proofs/NFTChain.lean) therefore takes an explicit predecessor chain. For each node, `checked_directory` requires either a live, type-consistent observation in a passing check or an independently established local `GoodNode` fact. The first previous link is absent and each later one names its predecessor.

The theorem derives distinct keys, strict global token order, unique IDs and exact membership by one strict successor search. `token_capacity` bounds the token count between the number of nodes and 32 times that number. `locate_parts` constructs the [lookup key](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L443-L464) using owner bits and the token suffix. `find_page` proves that a token in the chain occurs in the first page with a strictly greater key. Applying that result to [locatePage](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/NFTokenHelpers.cpp#L47-L71) requires that the supplied sequence represents the relevant ordered keys and that the view returns the corresponding successor and page. Directory completeness, reciprocal forward links, storage reads and the fallback on a missing successor remain outside that result.

## Issuer counters

[NFTCounts.lean](proofs/NFTCounts.lean) adds [32-bit fields](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L94-L95) into [32-bit totals](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/invariants/NFTInvariant.h#L56-L62). The [callback](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/NFTInvariant.cpp#L185-L199) handles the two sides independently, defaults absent counters to zero and includes a deleted account's terminal counters. `projection` proves that each result is the full mathematical sum reduced modulo 2³².

The [privilege switch](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L50-L69) reads `ChangeNftCounts` from the [mint and burn declarations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L284-L309). The [finalizer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/NFTInvariant.cpp#L201-L280) compares unsigned residues. [Success](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L685-L690) corresponds to [the zero code](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L476-L481).

| Transaction and result | Minted total | Burned total |
| --- | --- | --- |
| Type 25, success | Strict increase | Unchanged |
| Type 26, success | Unchanged | Strict increase |
| Every other pair | Unchanged | Unchanged |

`no_wrap_iff` gives the same comparison on mathematical sums when all four fit. A successful change requires a positive terminal account contribution even without that hypothesis. `increased_account` derives an increasing account contribution when the prior sum fits. `isolated_unchanged` proves that if only one row could change a protected counter then that row must preserve it, even under modular summation. `retained_total` splits the terminal total into surviving and discarded contributions. The invariant alone neither requires a unit increase nor counts actual NFT objects.

## Counter updates and IDs

[NFTSerial.lean](proofs/NFTSerial.lean) covers the [mint sequence allocation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/nft/NFTokenMint.cpp#L223-L279) from a supplied issuer root. It distinguishes an existing offset, first issuance with an issuer field or ticket, and the pre-incremented sequence case. `next_iff` reduces the overflow tests to `offset + priorMinted + 1 < 2^32` in natural numbers. `roundtrip` and `injective` prove reversibility of the [packed ID layout](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/nft/NFTokenMint.cpp#L134-L180) and [taxon transform and accessors](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/nft.h#L38-L102). Two consecutive successful allocations on the carried count and offset give distinct page suffixes.

`mint_step` and `burn_step` connect the specified issuer writes, including the [burn increment when the issuer is present](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/nft/NFTokenBurn.cpp#L58-L75), to the counter check. If all other rows preserve both counters, `counted_step` proves that a single modular increment passes the successful transaction check exactly when the old aggregate residue has room for one more.

All release comparisons assume faithful field decoding, key identity for both images, actual rule and result observations, and normal completion. These Lean functions do not implement the entire mint or burn transaction, establish reachability, verify the C++ compiler or prove the field projection from serialized ledger bytes.

