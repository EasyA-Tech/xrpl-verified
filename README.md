# XRPL Verified

**Formal proofs for selected XRP Ledger properties**

We used Lean 4 to prove properties of models based on [XRPLF/rippled 3.5.0](https://github.com/XRPLF/rippled/tree/fc46e966d221aea0b78d9d3088c5c0be4151b79f). The models cover questions such as where XRP goes during a payment, how swaps change pool reserves and when two groups of validators must agree.

**Partial verification · 14 December 2026**  
The saved [Lean kernel replay](evidence/kernel.log) covers **10,878 named theorems in 872 modules**. This count includes supporting lemmas and examples. It does not measure the percentage of the server verified. The results make no guarantee about a deployed validator or the live network.

[Research roadmap](#research-roadmap) · [Browse the proofs](ledger/proofs/) · [AMM proofs](payment/) · [Theorem index](evidence/inventory.json) · [Coverage by type](ledger/Coverage.md) · [Replay instructions](#reproduce-the-results)

## Start with one payment history

Imagine a series of ledgers, each containing one signed, direct XRP payment. If the payments succeed, can XRP disappear from the modeled accounts beyond the fees paid?

[The payment certificate](ledger/proofs/PayProof.lean#L16-L39) gives two equalities for every accepted history in this model.

```text
final sum of account balances + total fees = initial sum of account balances
final ledger header supply    + total fees = initial ledger header supply
```

The same certificate rules out duplicate payment packets. [The proof of run_iff](ledger/proofs/PayProof.lean#L56-L58) connects that certificate to the executable model. It assumes a canonical starting tree, separate account and history keys, a restricted account format and supplied signing primitives. See the [payment model and limits](ledger/PayProof.md). The [two example payments](ledger/RootVector.md) use deterministic test identities derived from public text. Never send funds to these addresses.

## What else can be checked?

| Question | Result | Scope |
| --- | --- | --- |
| Can a sequence of swaps drain a reserve or decrease the product of the reserves? | [Both reserves stay positive and their product cannot decrease.](payment/PoolSwapSequence.lean#L55-L64) A positive fee makes the increase strict. | [Exact-input swaps](payment/Sequence.md) in the integral XRP/MPT model, subject to per-trade bounds and no interleaved balance changes. |
| Can two groups of validators accept different ledger IDs at the same sequence? | [The IDs must agree](ledger/proofs/Consensus.lean#L259-L269) under the theorem's assumptions. | [Trust overlap, quorum, authentic signatures and signing histories](ledger/Consensus.md) are required. The proof does not establish that validators will eventually reach a decision. |
| Which protocol checks does the model cover? | [All 33 modeled checks](ledger/ProtocolView.md) have a proved acceptance criterion covering the original and retry views. | One stage of execution with typed inputs and normal returns. |
| How much of the protocol catalog is represented? | [Structural checks](ledger/Coverage.md) cover 86 transaction formats and 32 ledger entry formats, including uniqueness of type codes. | Complete behavioral verification remains open for every type. |

### Evidence from the implementation

Separate from the Lean theorem count, [solver checks](ledger/evidence/machine.log) cover contracts for 103 compiled entry points across 11 test images. The [implementation guide](ledger/Implementation.md) describes the instruction model, adapters and assumptions. In a separate [swap comparison](payment/PoolSwapNative.md), Lean and extracted C++ agreed on 49,864 cases at both compiler optimization levels tested. Finite comparisons leave other inputs open.

Two rounding observations are documented for review. A [quorum calculation](ledger/Consensus.md#rounding-in-the-default-quorum) can require one more validator than exact arithmetic predicts. An [issued-currency comparison](ledger/StepNear.md) accepts a value just beyond the decimal tolerance. Neither observation establishes a security failure or a mainnet incident.

## Reproduce the results

To inspect a claim immediately, run these commands at the repository root with Python 3. They read the saved statements and axiom lists without starting a build.

```sh
python3 lookup.py XRPL.PayProof.run_iff --statement
python3 lookup.py XRPL.PoolSwapSequence.sequence --statement
python3 lookup.py XRPL.Consensus.default_agreement --statement
```

To rebuild both Lean collections from source, install Lean 4.19.0 and Python 3. Run the following from the repository root. Use a fresh output directory outside the snapshot.

```sh
lean --version
python3 verify.py --report ../xrpl-replay
diff -u evidence/kernel.log ../xrpl-replay/kernel.log
```

The [combined checker](verify.py) checks file hashes and four instruction sequences, builds the modules, checks theorem dependencies and replays kernel declarations. The recorded [combined run](evidence/combined.log) reused 807 previously built ledger modules and loaded 65 additional modules. The command above rebuilds all 872. The [kernel log](evidence/kernel.log) records 58,586 safe declarations checked and 46,568 unsafe or partial entries skipped. The [index](evidence/inventory.json) gives the source file and axiom dependencies of each named theorem.

The [ledger report](ledger/README.md) covers 10,535 named theorems in the base collection. The payment supplement adds 343. Use the combined index for totals. For the four additional native comparison suites, add `--native` to the Python build command with a C++ toolchain installed. For the separate Rocq, compiled-code and solver checks, follow the [full toolchain instructions](ledger/Implementation.md) from inside `ledger/`.

## Research roadmap

1. Complete all transaction and ledger entry behaviors, including failure paths, interactions and amendment combinations. See the [open obligations by family](ledger/Coverage.md#open-obligations-by-transaction-family).
2. Prove the production C++ execution paths implement the models, including parsing, retries, state updates, persistence, recovery and concurrency.
3. Establish agreement and eventual progress across network delays, faults, changing trust lists and restarts under explicit network assumptions.
4. Connect the proofs to a specified build, configuration and amendment set. Recheck the affected properties when those inputs change.

The [full report](ledger/README.md#what-a-full-verification-would-still-have-to-prove) explains these limits. Bundled materials retain their [XRPL notice](ledger/sources/XRPL-LICENSE.md), [date header notice](ledger/sources/date.h) and [close-time license](ledger/close-time/LICENSE).
