# Comparing proposal methods against the release

**The pinned release declares Cosign unsupported.** The [feature registry](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/features.macro#L18) records `Supported::No` and `VoteBehavior::DefaultNo`. Both [proposal transaction formats](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L1166-L1190) name that feature. This offline comparison invokes the selected methods directly. It gives no evidence that a network accepts a proposal transaction.

The [runner](proposal-test/proposal_native.py) compared **20,509 distinct synthetic cases** at `-O0` and `-O2`. Both builds matched the [Lean fixture](proposal-test/ProposalFixture.lean) byte for byte. The [replay report](evidence/proposal.log) pins the input and output digests, phase statuses and control counts.

| Comparison | Cases | Observed outcomes |
|---|---:|---|
| Create | 8,997 | 426 successful insertions |
| Cancel | 2,168 | 440 successful removals |
| Direct deletion helper | 128 | 4 successful removals |
| Payload and ticket | 9,216 | 768 matching payloads and 5,760 permitted ticket uses |

A permitted ticket use can also reflect the absence of a proposal at that account and ticket number. The two payload counts overlap. A successful application here means that the extracted method returned success under the supplied observations.

## Source and model links

The runner checks SHA-256 digests of eleven source files. It inserts the selected method bodies unchanged into a temporary [adapter](proposal-test/proposal.cpp.in) for the primary comparisons.

* [TransactionProposalCreate.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/proposal/TransactionProposalCreate.cpp#L34-L342) runs preflight, preclaim and doApply. The fixture calls [ProposalCreate](proofs/ProposalCreate.lean) and [ProposalApply](proofs/ProposalApply.lean) with corresponding inputs. It checks nested types, expiration and ledger limits, keys and signature fields, conflicting outer tickets, account and signer observations, delegation, ticket presence and duplicate proposals. It compares phase codes, owner adjustment and any inserted row including the proposed fields, expiration, page and sponsor. The adapter checks the account and ticket used for the new key.
* [TransactionProposalCancel.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/proposal/TransactionProposalCancel.cpp#L21-L99) and [ProposalCancel](proofs/ProposalCancel.lean) cover a zero ID, absent proposal, live and terminal cases and owner, target, delegate and unrelated callers. Deletion also runs separately with absent, wrong-type and inconsistent rows, directory failure and missing owner. Phase code `999` marks a skipped phase. A failed application retains the old projection. Create reports only a new candidate, so a duplicate rejection yields no insertion.
* [ProposalHelpers.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/ProposalHelpers.cpp#L32-L192) and its [inline helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/ProposalHelpers.h#L18-L83) correspond to [ProposalHelpers](proofs/ProposalHelpers.lean). The payload cases compare `payloadMatches` and `canConsumeTicket`, and compare both neutralized field streams with [ProposalPayload.bytes](proofs/ProposalPayload.lean). The test varies all seven signature presence bits, three public-key states and several ordinary fields. Every call to `canConsumeTicket` has a ticket-based sequence proxy.
* Additional release code supplies the [sequence proxy](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L203-L218), [pseudo-type test](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L943-L954), [expiration comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/View.cpp#L53-L68) with its [default](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/View.h#L44-L74), [inner batch flag](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TxFlags.h#L44), [return codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383) and [success predicate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L685-L690). The runner extracts the six required type numbers from the [transaction registry](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/transactions.macro#L875-L1232).

Creation rejects a proposed LastLedgerSequence equal to the current ledger sequence. The terminal check for an existing proposal instead requires a strictly later ledger when relying on this bound. The expiration check uses the parent close time and includes equality. The fixture fixes the current sequence at 200 and parent close time at 100, then varies the fields around those values.

## Controls and replay

Each control changes one C++ operation in a separate temporary build. The runner requires these counts of differing outputs.

| Change | Disagreements |
|---|---:|
| Permit equality at creation’s last-ledger guard | 2 |
| Treat equality as terminal for existing proposals | 256 |
| Charge five reserve units for a Batch | 751 |
| Omit the delegated authorization branch | 144 |
| Skip public-key neutralization in payload matching | 512 |

From the package root, run with Python 3.10 or later, Lean 4.19.0 and a C++23 compiler supporting `std::expected` and ranges. The default is `clang++`.

~~~sh
python3 -B proposal-test/proposal_native.py
~~~

The default reads the packaged source archive and compiles the needed Lean modules in temporary storage. Use `--lean-path` to supply compiled modules, `--release` for a local source tree, and `--lean` or `--cxx` to choose executables. This is an optional check alongside the proof checker.

## Limits

The adapter uses synthetic numeric accounts, proposal IDs and account-ticket pairs. It supplies inner construction and preflight outcomes, local checks, pseudo-account observations, signer lists or extraction errors, permission results, balance and reserve decisions, directory outcomes and sponsor identity. Successful owner changes are compared as signed units. The adapter does not implement full accounting or persistent storage.

The test serializer only handles selected numeric fields, public keys and accounts in the payload cases. It manually omits the seven non-signing fields and writes big-endian values using the release [field numbers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L51-L354). The release helper itself resets the public key. Batch inner types are tested separately from this serializer. The payload results cover neither arbitrary nested objects nor the full STObject serializer.

The synthetic observations include combinations excluded by ordinary admission. These are finite differential checks. They establish no general equivalence to the compiled node, activation status beyond the pinned source declaration, signature validity, or outer publication.
