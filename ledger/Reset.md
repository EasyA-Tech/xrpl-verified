# Fee-claim reset in compiled code

The [reset binary](machine/reset.elf) covers 16 projections of the release's `Transactor::reset` and `resetToFeeClaim` helpers. It checks the capped fee, the payer's resulting balance, sequence or ticket effects, update calls, and the decision to preserve or reject the requested result after a protocol invariant check.

**All 16 counterexample queries returned `unsat`.** Three negative controls returned `sat`. The [results](evidence/reset/results.json) cover 763 RV64 instruction words and 621 terminal guards. Some guards may be infeasible. A second build and check reproduced the ELF, SMT queries and JSON byte for byte. A separate Z3 command-line run reproduced every saved query result.

## Fee and balance

[reset.py](machine/reset.py) copies unchanged decision bodies from XRPLF/rippled 3.5.0 at `fc46e966d221aea0b78d9d3088c5c0be4151b79f` into [reset.cpp.in](machine/reset.cpp.in). The [release reset](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1398-L1482) first discards the tentative view. The adapter models this by restoring the supplied base fields. `reset_discard` checks that it requests one discard.

The [payer selector](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1502-L1548) uses [the initiator](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L664-L677) and [the sponsorship flag](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/SponsorHelpers.h#L28-L35). A fee sponsor requires both the sponsor field and the fee sponsorship bit. Prefunding takes precedence over the co-signed account path.

Let F be the requested fee, B the selected payer's effective balance after discard, R the sponsor reserve and C an optional maximum fee. For nonnegative values, the checked fee f is as follows.

| Payer | Effective balance | f |
|---|---|---|
| Source or delegate | Account balance | min(F, B) |
| Co-signed sponsor | Sponsor account balance | min(F, max(B − R, 0)) |
| Prefunded sponsorship without a maximum | FeeAmount, or zero if absent | min(F, B) |
| Prefunded sponsorship with a maximum | FeeAmount, or zero if absent | min(F, B, C) |

A missing source, missing payer or missing ordinary balance returns `tefINTERNAL` (−192) and zero fee before any mutation of the restored fields. Otherwise `reset_fee` returns f even when later ticket consumption fails. `reset_balance` checks the local payer balance becomes B − f. `reset_present` checks that a zero remaining prefunded amount removes its optional field. Ordinary balances stay present even at zero.

The [balance query](evidence/reset/reset_balance.smt2) additionally combines the compiled fee and balance expressions on shared inputs. With the required rows and fields available and all four monetary inputs nonnegative, it proves

- 0 ≤ f ≤ F, f ≤ B and a nonnegative remaining balance
- remaining balance + f = B using signed 65-bit addition, which rules out a modular equality caused by overflow
- f ≤ C for a capped prefunded payer
- remaining balance ≥ min(B, R) for a co-signed payer, including when the initial balance was below reserve.

## Sequence, ticket and result

The binary includes [STTx::getSeqProxy](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STTx.cpp#L203-L218), [consumeSeqProxy and ticketDelete](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L864-L965) and [resetToFeeClaim](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1484-L1500).

| Projections | Checked behavior |
|---|---|
| `reset_sequence` | After the fee stage, a transaction with Sequence zero and a ticket field leaves the account sequence unchanged. Otherwise the helper writes transaction Sequence + 1 modulo 2³². An ordinary increment of the account's old sequence requires equal sequences below 2³² − 1. |
| `reset_count`, `reset_count_present`, `reset_ticket` | A ticket, successful directory removal and a present ticket count permit erasure on the ticket path. The count decreases modulo 2³² and a previous value of one removes the field. |
| `reset_proposal` | After ticket erasure, Cosign and a matching proposal lookup trigger the proposal deletion helper. |
| `reset_code` | After the early checks, inability to consume a ticket gives `tefBAD_LEDGER` (−195). Proposal cleanup propagates its supplied result. Other completed paths give success. |
| `reset_updates` | On success the source update runs first, followed by the payer update only if distinct. No update call occurs on failure. |
| `claim_scope`, `claim_checked_code`, `claim_checked_fee` | Exactly on reset success, the caller requests protocol-only checks with the original result and adjusted fee. The adapter records scope tag 2 for this request and zero for no request. |
| `claim_code`, `claim_fee` | A reset failure takes precedence. Otherwise a supplied invariant result equal to the original preserves it. A different result gives `tefINVARIANT_FAILED` (−182). The adjusted fee is returned in all cases. |

Local assignments can precede an error. For example, a proposal cleanup failure follows the payer debit and ticket erasure. A claim failure after the protocol check can follow successful update calls. These checks end at the helper boundary. The [outer application logic](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1827) determines whether a charge or any other state becomes final.

## Input encoding and limits

Each entry takes eight 64-bit words, in order. The four monetary arguments are signed. Packed fields below use 32-bit halves with the low half listed first.

| Argument | Meaning |
|---|---|
| `w` | Observation flags, then the proposal cleanup result in the upper half |
| `balance`, `fee`, `reserve`, `cap` | Raw payer balance, requested fee, sponsor reserve and maximum fee |
| `tx` | Transaction Sequence and TicketSequence |
| `acct` | Source Sequence and TicketCount |
| `code` | Result being claimed and return value of the protocol check |

Bits 0–4 of `w` denote source availability, ticket field, ticket availability, Cosign and proposal availability. Bits 10–17 denote successful directory removal, ticket count present, sponsor field, delegate field, prefunding, distinct payer available, balance present and maximum fee present. Bit 20 requests fee sponsorship. Repeated source lookups use the same availability. Source, delegate and sponsor use distinct role keys 1, 2 and 3. The sponsorship rows for the source and delegate use 4 and 5. The update trace appends each key as an octal digit.

The [checker](machine/check_reset.py) tests the exact projections across the full word domain, including inconsistent states. The widened monetary bounds use the narrower domain above. Optional raw slots matter only when present. The adapter uses wrapping signed arithmetic. Applying the full-domain conclusions to release [XRPAmount subtraction](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XRPAmount.cpp#L26-L38) requires representable intermediate results. Debug assertions are disabled.

The trusted boundary includes the observation mapping, the [instruction model](machine/verify.py) and Z3. The adapter uses supplied fields and helper results for storage, reserve computation, directory removal, proposal deletion and [invariant evaluation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1670-L1677). It abstracts [discard](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/ApplyContext.cpp#L45-L49) and omits owner-count accounting, validation of ticket identity, fee admission, sequencing eligibility, authorization, fee destruction and commit. The [base decisions](Transactor.md) and [fee-only Lean model](FeeOnly.md) are separate checks. There is no automatic refinement proof between those models and this ELF.

## Replay

The ELF SHA-256 is `53bd27d98f0374477fc59737d4be300889be7efaa260d372dd7ed8a495caaa43`. The build used Zig 0.17.1 targeting RV64 Linux musl, C++23 and optimization level 2. The solver was Z3 4.13.4. Negative controls change the reserve subtraction to addition, the sequence increment to two and the invariant failure result by one, each in a separate in-memory copy.

From the package root, with `RELEASE` set to the source checkout, run

```sh
scratch=$(mktemp -d)
export ZIG_GLOBAL_CACHE_DIR="$scratch/cache"
python3 -B machine/reset.py "$RELEASE" "$scratch"
cmp machine/reset.elf "$scratch/reset.elf"
python3 -B machine/check_reset.py "$scratch/reset.elf" "$scratch/queries"
diff -rq evidence/reset "$scratch/queries"
for q in "$scratch"/queries/*.smt2
do
  test "$(z3 -T:60 "$q")" = unsat || exit 1
done
```
