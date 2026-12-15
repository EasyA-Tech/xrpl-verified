# How a preflight result reaches application

[GateDispatch](proofs/GateDispatch.lean) · [ApplySteps](proofs/ApplySteps.lean) · [PreflightRange](proofs/PreflightRange.lean) · [Batch and final classification](BatchExecution.md)

The model follows the decision order in [applySteps.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L75-L223). It uses the [registry and activation table](Activation.md) for all 86 transaction declarations. Each transaction type supplies decisions that are particular to that type. The shared model takes these decisions as inputs. Proving them correct for every type and connecting every action to storage are separate obligations.

## Choosing rules and a transaction handler

`GateDispatch.check` checks the proposal and dry-run flags, models a caught exception, and dispatches through the release's table. An unknown type returns −264. A disabled rule or failed extra-feature check returns −273 on the ordinary route. The ordinary route derives the delegation, sponsor, batch, cleanup and public-key settings from the given rules. It uses the common stages with the declared mask, delegation permissions, extra-feature outcome, validity classification, type-specific check and post-signature result. The three [system types](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/system/Change.cpp#L34-L75) instead use the dedicated `CommonFlight.change` logic. The transaction consequences used by the queue remain outside the model.

`check_iff` characterizes exact success. `registered` requires a known type and an open type gate. `no_zero` shows that every passing request has a zero source exactly for types 100, 101 and 102. `ordinary` requires both type-specific results to be zero, consistent batch parentage and an enabled Batch feature for an inner transaction.

[Rules comparison](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Rules.cpp#L142-L163) uses the optional amendment digest. [Preclaim repeats preflight](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L422-L473) if the rules compare unequal, preserving the transaction, flags and optional parent batch ID. `changed` proves the previous result then has no influence. `matches_current` establishes agreement with a fresh check under three explicit conditions.

- The preset feature sets agree.
- An absent digest denotes an empty ledger contribution, and equal present digests have equal amendment membership.
- Per-type and validity observations are unchanged when the digest compares equal.

Digest equality alone does not prove those conditions. The [numeric scale selector](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Rules.cpp#L35-L108) is modeled separately. `guarded` and `outside` prove which feature choices cover large mantissa modes and when the small scale applies. The model does not implement thread-local guard creation or destruction.

## Preclaim and application

The following results concern a single observed call, including its returned code. They do not model side effects that produce those observations.

| Result | Claim |
|---|---|
| `PreflightRange.range` | The shared stages, dispatcher, specialized system branch and caught exceptions never produce positive codes when the two supplied NotTEC outcomes are nonpositive. |
| `ApplySteps.claim_iff` | Preflight succeeded, the claim stage returned normally, the common checks passed or the account was zero, and the type-specific preclaim succeeded. |
| `claim_tec` | For a nonpositive flight result, a code at least 100 comes from either a common fee test following all five early checks, or the type-specific claim following common success. |
| `current_iff` | Under the snapshot conditions above, the zero-source exemption is exactly the three system kinds for a successful current preclaim. |
| `invoke_iff` | The preclaim and apply view sequences must agree. The preclaim code must be zero or a fee-claim code on a non-retry pass. The second base-fee calculation must succeed. |
| `finish_iff` and `ordinary_application` | An applied result requires an invocation that actually returns an applied result. Every such ordinary transaction passed the registered and current type gates, both flight callbacks and all five early claim checks. |

The five checks are sequence or ticket, prior transaction and last-ledger constraints, sponsor, permission and signing, in that order. [The general model](CommonStages.md) gives their separate semantics. [The checked direct-payment profile](Validation.md) derives its ordinary common checks from the packet and stored snapshot. The aggregate model here also describes the case where the view changes between stages.

[The fee-claim decision](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/applySteps.h#L295-L311) uses the retry rule [in the same header](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/applySteps.h#L42-L45). [doApply](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/applySteps.cpp#L492-L537) rejects a sequence mismatch with −193 and returns −192 when the later base-fee calculation fails. The model maps a caught exception to −193 and false. A stop or modeled exception returns the supplied initial state. Whether the server actually discards every tentative write on each exception requires the implementation's view and exception guarantees. Agreement of the view sequence alone does not prove agreement of all its contents.

The exceptions and ordinary result observations must be consistent with their C++ paths. The model excludes an abort, process failure, memory corruption and uncaught language-level exceptions. It gives no global guarantee that a future retry will succeed.
