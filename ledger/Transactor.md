# Base transaction decisions in compiled code

The check covers **21 return-value contracts** in a RISC-V harness compiled from rippled 3.5.0 decision bodies. These include ticket selection, sequence eligibility, prior-transaction and ledger checks, sequence and ticket consumption, payer selection and fee debiting.

All 21 counterexample queries returned `unsat` in Z3 4.13.4, including an independent command-line replay of the generated SMT files. The harness has 465 instruction words including returns and 267 terminal guards. Some guards may be infeasible. An in-memory change to the ordinary sequence increment from one to two yielded `sat` as expected. Rebuilding the adapter and rerunning the checker produced identical ELF, SMT and JSON files.

## Connection to the implementation

[transactor.py](machine/transactor.py) copies unchanged C++ method bodies from the pinned release into [transactor.cpp.in](machine/transactor.cpp.in). It uses the release's `TER.h` and `SeqProxy.h`. The adapter supplies the surrounding ledger and transaction interfaces. [check_transactor.py](machine/check_transactor.py) independently specifies the policy and each projected result as bit-vector formulas. [verify.py](machine/verify.py) symbolically executes the emitted RV64 instructions and checks that there is no missing path or return value differing from the contract.

| Projections | What the contracts check | Release implementation |
|---|---|---|
| `seq_value`, `seq_ticket` | A present ticket selects the ticket path only when Sequence is zero. Otherwise the proxy holds Sequence. | [STTx::getSeqProxy](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L203-L218) |
| `check_seq`, `check_prior` | Result priority for missing source, incompatible sequence fields, future and past sequence, ticket age, existence and reservation, prior ID mismatch, last valid ledger and duplicate ID. | [eligibility checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L758-L862), [proposal gate](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/ProposalHelpers.cpp#L173-L192) |
| `consume_code`, `consume_seq`, `consume_count`, `consume_present`, `consume_erase`, `consume_cleanup`, `consume_owner`, `consume_dir` | Sequence assignment modulo 2³² or ticket handling. Checks the count and optional-field removal, directory removal, owner adjustment call, ticket erasure, proposal cleanup call and error propagation. | [consumeSeqProxy and ticketDelete](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L864-L965) |
| `payer_id`, `tx_payer`, `payer_type`, `payer_key`, `payer_field` | Both payer-ID selectors agree on the account, delegate or fee sponsor. The selected ledger target, balance field and payer type follow the presence of prefunding. | [getFeePayer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1502-L1548), [getInitiator and getFeePayerID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L664-L685), [isFeeSponsored](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/SponsorHelpers.h#L28-L35) |
| `fee_code`, `fee_balance`, `fee_present`, `fee_update` | Fee result, selected balance, field presence and update call. A co-signed sponsor's spendable balance respects the reserve. Prefunding respects an optional maximum. A fully spent prefunded amount removes its optional field. | [payFee](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L682-L756) |

A local fee decision does not imply a final charge. The helper checks payer availability even for a zero fee. The sponsor shortfall test applies to the two sponsor types. The normal account and delegate paths rely on checks elsewhere, including fee admission and any later reset. Likewise a proposal-cleanup error can occur after the local ticket mutation. These projections describe the helper's local state before any outer transaction rollback or reset.

## Adapter inputs

Each group receives a 64-bit observation word `w`. Bits start at zero. Word arguments for sequence numbers, ledger indices, sponsor flags, ticket counts and proposal results use the canonical RV64 representation of 32-bit values. The wrapper sign-extends 32-bit sequence and count outputs. Amounts are signed 64-bit values. The exact argument order is in [contracts()](machine/check_transactor.py).

| Bits of w | Observations in ascending bit order |
|---|---|
| 0–5 | Source readable, ticket field present, ticket exists, Cosign enabled, proposal exists, proposal payload matches |
| 6–9 | Prior ID field present, prior ID matches, last-ledger field present, transaction ID already exists |
| 10–11 | Directory removal succeeds, ticket count present |
| 12–14 | Sponsor field present, delegate field present, prefunded sponsorship exists |
| 15–18 | Selected payer row available, selected balance field present, maximum fee field present, ledger open |
| 19 | Sponsor signature field present. The harness removes the debug assertion, so this bit does not affect the decisions. |

The sponsorship fee flag is bit zero of the separate sponsor-flags argument. Role tokens 1, 2 and 3 denote source, delegate and sponsor. Payer keys 4 and 5 denote the sponsorship row for the source and delegate respectively. The adapter exposes lookup outcomes directly. It does not derive cryptographic keys or validate account identities. The optional raw balance and count are meaningful only when the corresponding presence flag is true. Removal clears the adapter's raw slot to zero.

For the ordinary account composition, `w = 0x18001` supplies an existing source, an available payer row and a present balance. With no ticket field, a successful sequence check requires equal account and transaction sequences. The consume helper writes the transaction sequence plus one, independent of admission. At the maximum unsigned sequence the machine projection wraps, so the stronger ordinary increment claim excludes that input.

## Limits and replay

The ELF uses Zig 0.17.1 with the RV64 Linux musl target, optimization level 2 and debug assertions disabled. The SHA-256 digest is `48c63b6183c9b30d14ca2884bcad1780886fe93fddb8640323fef10b969ba80a`. The proof ends immediately before each return. It trusts the ELF decoder, instruction model, solver, adapter and contracts.

The model uses signed arithmetic with `-fwrapv`. Applying its conclusions to [XRPAmount subtraction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XRPAmount.cpp#L27-L37) requires representable intermediate results because the production type can throw on overflow. The full bit-vector domain includes malformed balances, zero ticket counts and inconsistent ledger observations. Valid source-level interpretations require legitimate input state.

The check omits signature and delegation authorization, actual storage, transaction parsing, ID hashing, proposal payload comparison, reserve computation, the implementation of directory and owner-count changes, proposal deletion internals, fee admission, commit and rollback. The supplied account pointer for consumption is always nonnull. The adapter observes the later account lookup separately. Each projection compiles the same deterministic helper separately.

Run from the package root with Zig, Python and the Z3 Python bindings installed. Set `RELEASE` to the pinned source directory.

```sh
scratch=$(mktemp -d)
python3 -B machine/transactor.py "$RELEASE" "$scratch"
python3 -B machine/check_transactor.py "$scratch/transactor.elf" "$scratch/queries"
for q in "$scratch"/queries/*.smt2
do
  test "$(z3 -T:60 "$q")" = unsat || exit 1
done
```
