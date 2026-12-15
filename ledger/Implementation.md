# Compiled code, trust assumptions and replay

[Report](README.md) · [Proof composition](Composition.md) · [Replay script](tools/check.py)

## Reproduce the release checks

Run from the `ledger/` directory of this repository. The default replay uses temporary build directories, the bundled sources and already installed tools. It does not connect to a ledger, install packages or execute the RISC-V binaries. The native step compiles and runs local C++ test programs.

```sh
shasum -a 256 -c SHA256SUMS
sh verify.sh
```

A fresh `--save` directory preserves reports. An optional local Git checkout at the stated commit independently connects every bundled Git blob ID to the named release tree. This check reads the committed tree, so it does not rely on the working copy. Substitute the actual path to the checkout.

```sh
sh verify.sh --checkout /path/to/rippled --save ../replay-log
```

If the full toolchain is unavailable, run independent portions with `sh verify.sh --mode lean`, `--mode native`, `--mode smt` or `--mode rocq`. Only `release`, the default, runs all four. The Rocq-only run pins the bundled binary by hash and does not rebuild it. The SMT run also rebuilds the binary. A nonzero exit, solver timeout or unknown result fails the corresponding run.

| Prerequisite | Configuration used |
|---|---|
| Common | macOS arm64, Python 3.10.16, POSIX shell. Git is used for checkout verification and the Rocq dependency pin. |
| Extraction and C++ | Apple Clang 21.0.0 with C++23 and its standard library, via `c++`. Every mode except Rocq uses the C++ preprocessor. |
| Lean | Lean 4.19.0 and bundled Std. Use the [toolchain pin](lean-toolchain) with elan, a matching `lean` on PATH or an absolute `LEAN` executable path. |
| Machine checks | Zig 0.17.1 with its Clang and LLD, Z3 4.13.4 as both `z3` and a Python module. The shell wrapper searches common Homebrew locations if Python cannot import Z3. |
| Rocq | Rocq 9.2.0, Dune 3.23.1 and [Linux Process Semantics (LPS)](https://github.com/theorem-labs/rocq-linux-process-semantics/tree/d3f3a701d99afeee638963228562f4b5ff6e96ba) at `d3f3a701d99afeee638963228562f4b5ff6e96ba`. The checker expects an opam switch called `lps` in `$XRPL_FV_HOME/opam` and the matching source at `$XRPL_FV_HOME/lps`. The default base is `~/.cache/xrpl-fv`. |

The inherited [toolchain setup](close-time/tools/setup-toolchain.sh) records exact opam dependency versions. It is an optional macOS installer that uses Homebrew and the network, creates or modifies an opam root, disables sandboxing for the new root, checks out LPS and installs the library. Inspect it before use and choose an isolated `XRPL_FV_HOME` for a fresh setup. Install the specific Zig release separately if Homebrew supplies a different one. The release checker verifies the LPS checkout commit and Rocq major/minor version. It trusts the installed libraries. Tool versions can affect binary and query identity even for semantically equivalent builds.

## Which source was used

The target is [XRPLF/rippled 3.5.0](https://github.com/XRPLF/rippled/releases/tag/3.5.0), commit `fc46e966d221aea0b78d9d3088c5c0be4151b79f` and tree `36fbdd4254b7c048eeaa06066134bd2d48899faf`. The [source subset](sources/xrpl-3.5.0.tar.gz) contains 1,274 files with extensions `.cpp`, `.h`, `.hpp`, `.ipp` and `.macro` under `include/xrpl`, `src/libxrpl` and `src/xrpld`, plus the [ISC licence](sources/XRPL-LICENSE.md). This is a reproducible input subset. Its file count says nothing about verification coverage.

The checker pins the [manifest](sources/blobs.json) by SHA-256, recovers each Git blob hash from the archived bytes, checks archive membership and regenerates the catalog and its Lean propositions. The [amendment table](tools/amendment_table.py) is regenerated from that catalog and compared byte for byte. The [protocol check index](InvariantCoverage.md) has a separate offline reproduction command for the coverage table. The [Lean comparison](tools/AmendmentFixture.lean) computes all 113 identifiers again using the project's SHA implementation. The [date 3.0.4 header](sources/date.h) is separately hash-pinned and includes its MIT notice. With `--checkout` the manifest is also checked against Git. The archive, package hashes and checks are supplied together. For independent provenance, compare the source to a separately obtained release and retain a trusted copy of the archive digest.

## RISC-V results

Eleven small static RV64 binaries were built with Zig, C++23, `-O2` and `-DNDEBUG`. All disable compressed instructions. Exact flags and linker settings are in [build.sh](machine/build.sh), [decisions.py](machine/decisions.py), [payment.py](machine/payment.py), [transactor.py](machine/transactor.py), [operator_apply.py](machine/operator_apply.py), [reset.py](machine/reset.py), [channel.py](machine/channel.py), [invariant.py](machine/invariant.py), [guards.py](machine/guards.py), [fields.py](machine/fields.py) and [vault.py](machine/vault.py). Each exported symbol has a separate equivalence query. Inputs use the RISC-V calling convention, including sign extension of 32-bit argument words, canonical Boolean arguments and defined result widths.

| Artifact | SHA-256 | Functions | Instruction words | Terminal guards |
|---|---|---:|---:|---:|
| [entry.elf](machine/entry.elf) | `d3a122cb660ef9731f746f825f909aa009cd4a36f3cf3e92dda1c742e3bb5e9f` | 19 | 207 | 63 |
| [decisions.elf](machine/decisions.elf) | `ff4c4d85962c52602782a7e69a52db6da215dfac5a646d86bb4deb06c6eb333d` | 3 | 90 | 35 |
| [payment.elf](machine/payment.elf) | `f4de5144d5b473b833bf23f5500c50905f5615b5ab6a1c94d658a4c5fdb3516b` | 11 | 454 | 813 |
| [transactor.elf](machine/transactor.elf) | `48c63b6183c9b30d14ca2884bcad1780886fe93fddb8640323fef10b969ba80a` | 21 | 465 | 267 |
| [operator_apply.elf](machine/operator_apply.elf) | `69b7c365c4c9f32b28998eee416cb3bb803b518105246d456a9173312158f133` | 6 | 359 | 2152 |
| [reset.elf](machine/reset.elf) | `53bd27d98f0374477fc59737d4be300889be7efaa260d372dd7ed8a495caaa43` | 16 | 763 | 621 |
| [channel.elf](machine/channel.elf) | `98d0b05d13eb1405fe4fef7555df0979a6add34b45564948ca0c554edb459036` | 6 | 106 | 24 |
| [invariant.elf](machine/invariant.elf) | `2c752ded1fe7962bcf998da4470846f74be211a898e9a861aa1479761f594f33` | 5 | 179 | 137 |
| [guards.elf](machine/guards.elf) | `8256f502ab00aab2e234348faa528f562e4e4bb0697426083e8d45b50fb9c255` | 6 | 175 | 54 |
| [fields.elf](machine/fields.elf) | `51ec284639341dbae38b469de38c208b4182321ededfd07e217065787cf8b524` | 4 | 207 | 175 |
| [vault.elf](machine/vault.elf) | `062a99a91b0313cea898bb9f77edd248beb76ff9f4d4a718e03e79a7c2fc3c0e` | 6 | 73 | 22 |

The first binary [wraps release headers](machine/entry.cpp). Each row specifies the return value for all inputs of the listed widths.

| Functions | Contract and source |
|---|---|
| `valid`, `next_res` | [LedgerTiming.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/LedgerTiming.h#L17-L118). Signed 64-bit seconds are in the set 10, 20, 30, 60, 90, 120 exactly when valid. For 32-bit unsigned resolution and sequence, disagreement moves one bin up and agreement every eighth ledger moves one down, with endpoints clamped. Other agreements preserve the bin. Invalid bins give 30 in this build. The binary includes sequence zero and invalid bins even though upstream asserts nonzero sequence and documents a valid-bin precondition. |
| `rounded`, `effective` | [LedgerTiming.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/LedgerTiming.h#L120-L185). All unsigned 32-bit times, resolutions and predecessor times. Rounding uses wrapped addition of half a bin before subtracting the remainder. A zero time or resolution leaves the rounding input unchanged. Effective time leaves the epoch unchanged, otherwise taking the unsigned maximum of the rounded time and the wrapped successor of the predecessor. The stronger boundary property below has additional premises. |
| `add_fits`, `add_value`, `sub_fits`, `sub_value` | [MathUtilities.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L12-L41). A widened 65-bit signed result defines the fit test for 64-bit inputs. The value wrapper returns the exact representable result and zero on overflow. Use the flag to distinguish a valid zero. Multiplication has a [separate model proof](Arithmetic.md). |
| `proxy_lt`, `proxy_eq`, `proxy_le`, `proxy_gt`, `proxy_ge` | [SeqProxy.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SeqProxy.h#L108-L137). Compare an unsigned 33-bit value with the ticket flag above the 32-bit sequence or ticket. |
| `local_error`, `malformed`, `failure`, `retry`, `success`, `claim` | [TER.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L662-L696). Predicates over signed 32-bit inputs for −399 through −300, −299 through −200, −199 through −100, −99 through −1, zero and 100 or more respectively. They classify numbers, leaving gaps. They do not determine which result a transaction returns. |

The second binary uses [three extracted decision functions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/consensus/Consensus.cpp#L17-L247). Its translation unit keeps the decision bodies, uses inert logging, substitutes logging parameters, extracts the result enum and includes the needed part of [ConsensusParms](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/ConsensusParms.h#L69-L111). Equivalence to the original logging, full parameter object, exceptions and caller environment is assumed for these local decisions.

| Function | Contract domain |
|---|---|
| `reached` | Agreement and peer counts are unsigned 16-bit values, plus proposing, late and stalled flags. Checks the default 80% test and the zero-peer and stall branches. |
| `decision` | Previous, current, agreeing and finished counts are unsigned 16-bit values. Previous and elapsed milliseconds are unsigned 32-bit values. Includes both stalled and proposing flags. The ordered outcome tests cover No, Yes, MovedOn and Expired. |
| `should_close` | Three unsigned 16-bit counts, a pending-transaction flag and four signed 32-bit durations in milliseconds. Idle time is an input. The proof covers the decision with those inputs, leaving their calculation to the caller. |

### Payment, Transactor and final application

Four more binaries place selected release code inside adapters with explicit scalar inputs for the surrounding ledger and application. These four builds include `-fwrapv`. Each return value projection is checked separately, so several symbols can cover different observations of a single helper. The evidence counts each wrapper once, including duplicated instructions in different projections.

| Guide | Scope |
|---|---|
| [Payment](Payment.md) | Feature and flag checks, local preflight and preclaim, single-signing authority, deposit preauthorization and native transfer results. |
| [Transactor](Transactor.md) | Sequence or ticket checks, prior transaction checks, consumption, ticket and proposal effects, payer selection and fee deduction. |
| [Final application](Operator.md) | Result selection, persistent changes interface, invariant and reset observations, metadata retry, application flag, branch and fee destruction. |
| [Reset](Reset.md) | Reset fee, original payer reconstruction, sequence or ticket effects and forwarding of the protocol-only invariant result. |

Two additional groups substitute guarded return expressions from the actual ELF projections on shared inputs. [Local payment flow](evidence/flow/results.json) combines 18 projections, with nine safety queries and six satisfiable cases. Debit and credit were split after a combined solver timeout. Conservation uses those proved equalities and a separate widened arithmetic identity. [Final application flow](evidence/commit/results.json) combines 17 projections, with ten safety queries and seven satisfiable cases. The two groups overlap. They specialize the directly admitted transfer under a fully covered fee. The final selection of staged or original account effects is part of the test harness. The connection to the [Lean routing proof](Routing.md) still needs a machine-checked translation.

### Channel deadlines

The seventh binary uses the [channel time helpers and scheduling expressions](Channels.md#settlement-deadlines-and-compiled-evidence). Its [six queries](evidence/channel/results.json) include strict and inclusive comparisons, optional deadlines, wraparound and saturation, and both the funding and closure paths. It substitutes the clock, rules, field access and surrounding control flow. These projections do not apply a complete transaction.

### XRP invariant checks

The eighth image extracts the three [accounting checkers](InvariantAccounting.md#compiled-checks) with scalar inputs, logging disabled, fixed-width substitutes and `-fwrapv`. The SMT run regenerates the five Lean return terms. For the two accumulator outputs the checker proves generic limb arithmetic and field selection for every path. It also checks unnormalized return comparisons in Z3 before saving the normalized queries. cvc5 checks only the saved versions. The transformation and Z3 expression simplification are trusted.

The ninth image adds [six contracts for five more checks](GuardView.md#six-compiled-contracts-for-five-checks). It covers the two terminal trust-line checks, offers, escrow and MPToken amounts, and account creation. The SMT stage regenerates the return formulas. The instruction model handles aligned 64-bit reads at constant addresses within a single read-only segment. The [Lean substitution proof](proofs/GuardMachine.lean) relates these six expected results to the application model under the stated width assumptions.

The tenth image adds [four contracts for the immutable-field and amount checks](FieldPolicy.md#what-reached-machine-code). The [combined substitution](proofs/JournalChecks.lean) includes the preceding five checks and both of these checks on every attempt. The build validates the field masks against the release field list and the SMT stage regenerates the four expected formulas.

The eleventh image adds [six vault helper contracts](VaultInvariant.md#compiled-helpers) for date comparisons, phase selection, optional fee-adjusted movements and the matched deletion branch. The expected formulas are regenerated in Lean. These checks rely on scalar adapters and the arithmetic conditions in the vault chapter. All 32-bit clock and date arguments enter registers sign-extended to 64 bits under the RV64 calling convention. The specification interprets the date itself as unsigned.

The [loan comparison](LoanInvariant.md) is an optional native replay. The [saved report](evidence/loan.log) records 10,860 matched cases and 557 changes in the altered boundary control. A separate, optional structural check for clawback reads the same pinned checkout.

~~~sh
python3 -B tools/claw_table.py /path/to/rippled proofs/InvariantClaw.lean
~~~

### What the solver established

The [symbolic executor](machine/verify.py) reads the ELF load segments and function symbols. It interprets the restricted instruction set used here, forks paths at branches and stops **at** the return instruction. Unsupported operations, loops, escaped function ranges, unvisited instructions, nonconstant or out-of-range loads, stores and writes outside the permitted temporary and argument registers fail the run. A terminal guard is a formula describing one path. Different guards need not all be feasible.

The checks rule out missing paths and incorrect return values on the stated domains. The accumulator checks split those obligations as described above. Z3 reported `unsat` on all 103 counterexample queries. The [reset balance query](Reset.md) adds a widened joint fee and balance relation. The checker compares summaries and query bytes with the saved evidence and runs each file with the Z3 CLI. This gives 135 saved queries in all, comprising **122 unsatisfiable counterexample searches** and **13 satisfiable feasibility checks**. Twenty-one more checks in memory alter individual instructions and require the corresponding contract to fail. All 21 report `sat`.

The executor and specifications share arbitrary deterministic 32-bit unsigned division and remainder functions where the machine uses `DIVUW` or `REMUW`. Agreement for every interpretation includes the real unsigned operations. It does not establish the arithmetic laws of those operations. A direct bit-vector remainder attempt for rounding timed out. The final checks use the shared-function argument plus the independent exact timing proofs below. [DecisionWidth](Composition.md#proposal-percentages-at-machine-width) treats nonzero peer counts separately.

The SMT stage also regenerates [all eleven Payment formulas](proofs/PaymentTerms.lean) with [a syntax translator](machine/payment_terms.py) and compares the entire generated Lean source. The [validated payment proof](Validation.md) relates those formulas to the same input and output rows used by the account and history proofs. The translation and observation mapping are additional trusted steps. The Lean-only mode checks the saved definitions and does not regenerate them.

This evidence trusts the Python ELF reader, instruction translation, contracts, solver and runtime. The default CLI and Python runs both use Z3. A second solver checked the saved formulas separately. There are no independently verified solver proof certificates. The result concerns these particular wrapper bytes and their return values. It does not establish defined C++ behavior in every other context, compilation correctness, safety on another platform, process termination or full-node behavior.

## Rocq instruction proofs for the release

[Timing.v](machine/Timing.v) proves machine-step theorems for **two of the 103** entry points using the LPS semantics. The replay reconstructs the memory image and instruction facts from the pinned `entry.elf` and builds the proof from source. The functions begin at `0x11138` and `0x11154`, spanning seven and ten instruction words respectively.

- `rounded_code` and `effective_code` cover all 32-bit input values including zero resolution. They reach the modeled JALR return target with the specified result, unchanged memory and ROM and unchanged registers outside a0–a2 and a0–a3 respectively. These theorems use concrete arithmetic.
- `effective_boundary` assumes a positive close time, a permitted resolution and a predecessor strictly below 2³² − 1. The result is strictly later than the predecessor. It is either its successor or a bin boundary within half a bin of the supplied close time. The successor case is essential near the timestamp limit.

The [assumptions report](evidence/rocq-3.5.0.log) lists 13 allowed primitive dependencies per theorem. The checker rejects entries outside the inherited [allow-list](close-time/allowed-axioms.txt). These results rely on Rocq, its primitives, the LPS semantics, the binary snapshot and the correspondence of the model to the machine. No process-level theorem for a 3.5.0 server is claimed.

### Earlier proof reused separately

The [prior xrpl-verify project](https://github.com/platonicsocrates/xrpl-verify/tree/31fa369eba7943408286c6403fa2c6cec9070b06) supplied the MIT-licensed [proof infrastructure](close-time/LICENSE) and close-time specification. A separate replay of that project targeted rippled commit `82217fbd0ac4234c3a97fedcf94f35e5796aa9f2`. Its [replay output](evidence/rocq-original.log) and [assumptions](evidence/rocq-original-assumptions.log) relate to a small harness with SHA-256 `b7335d41d947f9aba48913556f7b42dd2926a9b50041ec649b9ee05f5825b257`. The old instruction theorem assumes nonzero resolution. The old harness termination and interpreter checks apply only to that binary.

The default replay uses selected prior proof files but does not rerun the older harness. Its [separate script](close-time/tools/check.sh) writes to its working copy, recreates build directories and may fetch an older source tree. Use a disposable copy with an isolated toolchain cache to repeat that historical run.

## Lean and native evidence

[The checker](tools/check.py) builds all 807 Lean modules in fresh directories with `--trust=0` and warnings as errors. It rejects source occurrences of proof placeholders, new axioms, unsafe declarations and native decision shortcuts. The checker splits the dependency audit and statement export into groups of at most 1,600 names to keep Lean within its stack limit. It queries `#print axioms` for all 10,535 named theorems, allowing only `propext`, `Quot.sound` and `Classical.choice`. Read the [actual statements](evidence/statements.txt) and [dependencies per theorem](evidence/lean.json). Axiom checks do not establish the truth of premises in a deployed system. Compilation of the Lean models is independent of the SMT and C++ checks.

[KernelReplay.lean](tools/KernelReplay.lean) loads the newly compiled modules and selects their safe, total declarations that are absent from a fresh Init and Std environment. It rejects new axioms in the selection. For each module, Lean's `Environment.Replay.replayConstants` submits declarations to the kernel again. The tool compares every constructor and recursor with the generated kernel entry, including recursors for nested inductive types. It carries the checked kernel environment forward between modules and resets the elaborator's module-local index. The tool checks that every selected declaration is present afterwards and that every named theorem in the inventory was replayed as a theorem. The [kernel report](evidence/kernel.log) includes generated declarations and separately counts entries marked unsafe or partial. Those entries are outside this kernel pass. The proof count includes none of them.

The second pass uses the same Lean version, kernel and standard library. It provides a fresh check of the project declarations and their dependencies. It does not verify the standard library implementation, the kernel or the compiler, or establish a connection to validator behavior by itself.

The [native bridge](tools/bridge.py) extracts definitions from the pinned source, substitutes surrounding types, rule selection and error handlers, and compiles with C++23 and fast math disabled. These are finite comparisons, separate from the deductive proofs.

- The [serializer tests](tools/bridge_test.cpp) compare 918,745 legal length encodings, all complete candidate length headers including 11,241 rejected ones, and all 65,025 valid field ID pairs. They also check preservation of a one-byte sentinel on round trips.
- The prefix test compares the extracted [signingPrefix](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Sign.cpp#L51-L73) on all 12 role, mode and amendment combinations with the numeric bytes in the Lean model.
- The extracted [quorum calculation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/xrpld/app/misc/detail/ValidatorList.cpp#L1849-L1850) reproduces the 25/18 example. [quorum_check.cpp](quorum_check.cpp) separately compares an integer binary32 model with transcribed C++ expressions for 131,072 scalar cases and 525,825 count pairs. See the [observations](evidence/native.log) and [arithmetic interpretation](Consensus.md#rounding-in-the-default-quorum).

- [The template harness](tools/template_native.py) runs the extracted C++ template algorithm against the same 8,276 cases as [the Lean generator](tools/TemplateFixture.lean). Both match the [recorded transcript](evidence/template-cases.txt), including 4,593 successful layouts, 955 missing fields, 48 explicit defaults and 2,680 disallowed leftovers. See [substitutions and case ordering](FormatCheck.md#native-template-cross-check).
- [The fee harness](tools/fee_native.py) and [Lean schedule comparison](tools/FeeFixture.lean) both match the [6,916-case fee transcript](evidence/fee-cases.txt). See [case selection and substitutions](FeeSettings.md#native-comparison).
- [The preflight harness](FlightNative.md) checks 21,858 distinct cases at both -O0 and -O2. Three control changes alter 2,074, 27 and 248 results respectively.
- [The encoding harness](EncodingNative.md) checks 806 rows, 330 public table bytes and both optimization levels. A width change alters 14 results. An independent integer calculation checks expected values.
- [The Batch harness](BatchExecution.md#native-comparison) checks 39,348 inner sequences and 1,333 outer cases at both optimization levels. Removing atomic abort changes 9,830 results.
- [The DID harness](DID.md) checks 4,881 distinct cases at both optimization levels. Reserve and length changes affect 516 and 2,490 results. The seven native controls supplement the fifteen machine-code changes.
- [The pause harness](tools/phase_native.py) compares 5,208 inputs with the [Lean fixture](tools/PauseFixture.lean) under separate and fused evaluation. Both unoptimized and optimized builds reproduce the [transcript](evidence/pause-cases.txt).
- The [domain](tools/domain_table.py), [sponsorship](tools/sponsor_sources.py) and [MPToken transfer](tools/transfer_table.py) cross-checks validate selected declarations and constants against the source. [The field extractor](machine/immutable_table.py) regenerates the 36-code Lean table. These are structural checks.
- [The AMM comparison](InvariantAMM.md) runs the extracted release methods and Number arithmetic against [22,176 Lean verdicts](evidence/amm-cases.txt). A separate [broker test](InvariantBroker.md) checks 7,970 scenarios.
- [The privilege table check](tools/mpt_sources.py) verifies the 86 transaction privilege masks and pinned MPToken invariant sources. [The tuple index](InvariantCoverage.md) maps both directions of [acceptance](proofs/ProtocolIff.lean) to the named checks.
- [The invariant scan](tools/invariant_table.py) compares the ordering of 33 checks, hook bodies, deletion permissions, cleanup rules and lookup lists with the source subset. This is a text check.

A separate [Lean runner](tools/DecodedFixture.lean) exercises [nested field checks and local predicates](Decoded.md). It covers the required-field shapes of the 86 transaction formats, all 591 individual required-field omissions and duplicates, and boundary cases. No native comparison is claimed for this runner.

These checks do not exhaust arbitrary byte streams, signatures, object encodings, validator configurations or executions of the full server.

The [bridge comparison](BridgeNative.md) independently checks the native transfer and claim finalizer and selected division logic on 20,444 cases against [the recorded report](evidence/bridge.log). Its separate offline command is `python3 -B bridge-test/bridge_native.py`.

The [oracle comparison](OracleNative.md) checks 17,054 cases against [the recorded report](evidence/oracle.log). Run it separately with `python3 -B oracle-test/oracle_native.py`.

The [proposal comparison](ProposalNative.md) exercises 20,509 cases for an unsupported amendment. Compare [the recorded report](evidence/proposal.log) with `python3 -B proposal-test/proposal_native.py`.

The [credential and domain comparison](CredNative.md) covers 10,114 synthetic cases. Compare [the saved report](evidence/cred.log) with `python3 -B cred-test/cred_native.py`.

The [delegation comparison](DelegateNative.md) covers 10,311 synthetic cases at each of two optimization levels. Compare [the saved report](evidence/delegate.log) with `python3 -B delegate-test/delegate_native.py`.

Twenty-three additional C++ comparisons exercise order handling and payment routing. Each linked guide explains extraction, replay, observations and exclusions.

| Comparison | Coverage | Evidence |
|---|---|---|
| [Admission and cancellation](OfferNative.md) | 19,006 synthetic cases | [Report](evidence/offer.log) |
| [Placement](OfferPlacement.md) | 2,944 applications, including 264 hybrid placements | [Report](evidence/placement.log) |
| [Crossing](CrossingNative.md) | 7,091 applications with supplied engine replies and arithmetic outcomes | [Report](evidence/crossing.log) |
| [Path construction](PathNative.md) | 14,664 step and strand inputs | [Report](evidence/path.log) |
| [XRP endpoints](XrpCheckNative.md) | 21,784 endpoint inputs | [Report](evidence/xrpcheck.log) |
| [MPT endpoints](MptCheckNative.md) | 42,496 endpoint inputs | [Report](evidence/mptcheck.log) |
| [Trust-line admission](DirectCheckNative.md) | 50,486 cases | [Report](evidence/directcheck.log) |
| [IOU arithmetic](IouCheckNative.md) | 54,368 inputs | [Report](evidence/ioucheck.log) |
| [Direct IOU steps](CreditCheckNative.md) | 31,209 inputs | [Report](evidence/creditcheck.log) |
| [Binary path fields](WirePathNative.md) | 2,513 sequences | [Report](evidence/wirepath.log) |
| [Deferred credits](SandboxNative.md) | 16,845 sequences | [Report](evidence/sandbox.log) |
| [Payment admission](PaymentCheckNative.md) | 37,862 cases | [Report](evidence/paymentcheck.log) |
| [Payment application](PaymentApplyNative.md) | 28,636 cases | [Report](evidence/paymentapply.log) |
| [RippleCalc](RippleCalcNative.md) | 20,073 cases | [Report](evidence/ripplecalc.log) |
| [Legacy token rates](LegacyCheckNative.md) | 52,192 cases | [Report](evidence/legacycheck.log) |
| [Asset dispatch](DispatchNative.md) | 16,266 calls across all nine type combinations | [Report](evidence/dispatch.log) |
| [Payment passes](FlowNative.md) | 14,813 inputs and 27,392 completed passes | [Report](evidence/flow.log) |
| [Single strand and selection](StrandNative.md) | 16,688 inputs | [Report](evidence/strand.log) |
| [Book iteration](BookStepNative.md) | 15,656 policy, construction and iteration cases | [Report](evidence/bookstep.log) |
| [Book payments](PassNative.md) | 15,100 reverse, forward and validation cases | [Report](evidence/pass.log) |
| [IOU tolerance](StepNear.md) | 11,313 cases including 10,859 floating-point triples | [Report](evidence/near.log) |
| [Order selection](StreamNative.md) | 529 BookTip histories and 7,034 OfferStream cases | [Report](evidence/stream.log) |
| [Directories](DirectoryNative.md) | 15,759 operations, including multistep traces | [Report](evidence/directory.log) |

## Independent fixture comparison

[Fixture.lean](tools/codec/Fixture.lean) exports four [byte strings](evidence/fixture-bytes.txt) from the proof definitions. The default Lean replay compares the export byte for byte and checks the four lengths and byte ranges. The separate [Node test](tools/codec/cross.cjs) uses ripple-binary-codec 2.11.1. With Node 24.18.0, it decoded and re-encoded the 171-byte Payment, reproduced its 109-byte single-signing message and reproduced the 291-byte successful metadata and the 151-byte hypothetical reset metadata. It checks the [decoded objects](evidence/fixture-decoded.json), result codes, sequence, account roles, old and new balances and flag values. The reset tag tests an encoded value, independently of whether the payment could trigger that fallback.

The default Lean replay also runs [PayFixture.lean](tools/codec/PayFixture.lean) against a fixed expectation of three paid cases, two fee claims including one with history writes, and ten rejections. The [example guide](PayFixture.md) distinguishes the public signature tuples, the Lean allowlist, golden digests and synthetic account states.

[PaySignedFixture.lean](tools/codec/PaySignedFixture.lean) runs the [signed history model](PayProof.md) in the default Lean replay. The three two-child runs produce three paid marks and three fee claims. They check the schedule, prior history, the account scan and sums, the sequence scan and the final checked burn. Eight separate inputs are excluded.

The first fixture uses dummy key and signature bytes. The [signed account examples](RootVector.md) contribute 47 more [byte strings](evidence/account-bytes.txt). The default replay runs an independent [Python hashlib calculation](tools/codec/check_account.py). The separate [Node check](tools/codec/account.cjs) also derives two public test identities, signs and checks the messages with Ed25519 and performs six negative checks. [The history cases](SkipFixture.md) run the [validated one-payment builder](Validation.md) and add 51 [byte strings](evidence/skip-bytes.txt) checked by [a third program](tools/codec/skip.cjs). These three Node scripts check 102 byte strings.

[PayExport.lean](tools/codec/PayExport.lean) exports [69 additional buffers](evidence/signed-history.txt) from three histories at heights 255 to 257. [The history comparison](tools/codec/history.cjs) verifies the two public Ed25519 signatures, re-encodes the packets, and reconstructs the accounts, fees, history records, transaction metadata, framed leaves, SHAMap roots and header preimages and hashes. Its inputs include the [existing public packet data](evidence/account-decoded.json), case choices and initial history pattern. The first four Node comparisons cover 171 byte strings with some repeated values.

[BookFixture.lean](tools/codec/BookFixture.lean) checks [multiple payments per ledger](BookProof.md) in the default run. [BookExport.lean](tools/codec/BookExport.lean) adds [19 buffers](evidence/book-bytes.txt) for the example with two paid transactions. The main check compares the entire export and its buffer lengths. The fifth [Node script](tools/codec/book.cjs) independently calculates the two signatures’ verification results, candidate set root, transaction and account roots, and the child header. The first five offline Node comparisons cover 190 byte strings.

[BridgeExport.lean](tools/codec/BridgeExport.lean) exports [12 further buffers](evidence/bridge-bytes.txt). The default Lean check validates the six native witness message layouts and digests against the saved bytes. A [sixth Node check](tools/codec/bridge.cjs) independently encodes and hashes the messages, bringing the subtotal to 202 buffers.

[OracleExport.lean](tools/codec/OracleExport.lean) adds [ten buffers](evidence/oracle-bytes.txt) for two rows, two packets, two signing preimages, one keylet preimage and three digests. [The seventh comparison](tools/codec/oracle.cjs) uses the independent codec and Node hashing. These seven comparisons cover 212 buffers.

[CredExport.lean](tools/codec/CredExport.lean) adds [eleven buffers](evidence/cred-bytes.txt) for five records, three preimages and three digests. [The eighth script](tools/codec/cred.cjs) verifies these. [CredScenarioKeys.lean](tools/codec/CredScenarioKeys.lean) evaluates the [two addresses](evidence/scenario-keys.txt) used in the [combined example](CredProof.md). Run this optional comparison using `LEAN_PATH=/path/to/compiled/modules lean --trust=0 -DwarningAsError=true tools/codec/CredScenarioKeys.lean`. The [ninth script](tools/codec/scenario.cjs) computes both addresses independently and requires distinct values. These nine comparisons cover 225 buffers. [DelegateExport.lean](tools/codec/DelegateExport.lean) adds [ten buffers](evidence/delegate-bytes.txt) for four rows, three key preimages and three digests. The [tenth comparison](tools/codec/delegate.cjs) also checks that all three addresses used in [the revocation example](DelegateProof.md) differ. These ten comparisons cover 235 buffers. [OfferExport.lean](tools/codec/OfferExport.lean) adds [55 buffers](evidence/offer-bytes.txt), including four complete positive Offer records and the book and page identifiers. The [eleventh comparison](tools/codec/offer.cjs) checks those buffers and the distinct hybrid addresses in [the offer example](OfferProof.md). Those eleven comparisons cover 290 buffers. [DirectoryExport.lean](tools/codec/DirectoryExport.lean) adds [39 buffers](evidence/directory-bytes.txt) covering 12 DirectoryNode records, their page data and the four-key check for [the hybrid example](DirectoryProof.md). The [twelfth comparison](tools/codec/directory.cjs) brings the total to 329 buffers. Separately, the [book interval check](tools/codec/BookBoundsExport.lean) verifies that each of the two book searches can reach its own directory and excludes the other three keys. The checker recomputes this condition from the exported bytes.

To regenerate the additional Lean buffers, run `python3 -B tools/codec/check_history.py`. This optional replay builds the relevant modules in a temporary directory. It accepts `--lean-path` with a directory of compiled proof modules. The main Lean check runs the scenarios and checks their assertions. The additional export is a separate byte-for-byte comparison.

To repeat these optional comparisons, install the pinned Node dependencies in an empty scratch folder. The command may contact npm if the packages are missing from the local cache. The normal verification command needs no Node installation.

~~~sh
evidence="$PWD/evidence"
scratch=$(mktemp -d)
cp tools/codec/*.cjs tools/codec/package*.json "$scratch/"
(cd "$scratch" && npm ci --ignore-scripts --no-audit --no-fund &&
  node cross.cjs "$evidence" && node account.cjs "$evidence" && node skip.cjs "$evidence" &&
  node history.cjs "$evidence" && node book.cjs "$evidence" && node bridge.cjs "$evidence" &&
  node oracle.cjs "$evidence" && node cred.cjs "$evidence" && node scenario.cjs "$evidence" && node delegate.cjs "$evidence" && node offer.cjs "$evidence" && node directory.cjs "$evidence")
~~~

These finite comparisons exercise the example encodings and independently calculated commitments. They do not prove the release cryptography or full ledger construction.

## Second solver replay

The [independent replay script](tools/check_cvc5.py) parsed the saved SMT-LIB files with cvc5 1.3.1. The [result file](evidence/cvc5.json) records every input SHA-256 digest, cvc5 answer and expected Z3 answer. All 135 agreed, including 122 unsatisfiable counterexample queries and 13 satisfiable feasibility cases. The modified instruction checks run only in the Z3 harness. The second solver checks the emitted formulas. It shares the same assumptions about the model, C++ extraction, ELF decoding and the encoding of properties.

With cvc5 1.3.1 installed as a Python module, run the optional check from the package directory. The command returns a nonzero exit code for any omitted, undecided or disagreeing result in this set.

~~~sh
python3 -B tools/check_cvc5.py . > ../cvc5-replay.json
~~~

Each attempt has a 45-second limit. An undecided pure bit-vector result triggers a retry with eager bit-blasting. Every saved result in this run used the default mode. The default release replay does not require cvc5.
