# Conditional progress of local decisions

[Progress.lean](proofs/Progress.lean) contains 17 theorems using [Consensus.lean](proofs/Consensus.lean). The results concern two local helpers under the default timing parameters of rippled 3.5.0. They establish bounds on the values returned when a node makes a call. They do not establish that the server schedules the call, that the network converges, or that a ledger becomes validated.

## When the open ledger should close

The [open phase](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Consensus.h#L1214-L1281) supplies separate clocks for elapsed open time and time since the previous close. The latter can be negative. The exact [decision rule](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/consensus/Consensus.cpp#L17-L89) is formalized in `close_iff`.

* With transactions pending, a call at open time **300,000 ms or later** returns true. The previous round can delay closing by half its duration, but a duration above 600,000 ms already causes immediate closure.
* With no transactions, an elapsed time since the last close of **240,000 ms or more** suffices for [all permitted resolutions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/LedgerTiming.h#L17-L24). The idle interval is the larger of 15 seconds and twice the prior resolution. The helper can close earlier based on peer counts or unusual timestamps.
* If the second clock trails the open timer by at most `lag` milliseconds, **max(300000, 240000 + lag)** suffices even when transactions appear or disappear between checks. The proof does not infer a clock offset from the protocol.

These are sufficient bounds. The boundary examples also show that reducing either of the first two uniform bounds by one millisecond can change the answer.

## When the proposal helper gives an answer

The [proposal check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/consensus/Consensus.cpp#L160-L247) uses [default parameters](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/ConsensusParms.h#L69-L111). For previous duration `p` in nonnegative integer milliseconds, every call at or beyond the following bound returns Yes, MovedOn or Expired.

```text
max(p + 1950, min(max(10 × p, 15000), 120000) + 1)
```

**120 seconds is not a universal deadline.** With a previous duration of 120,000 ms, four previous proposers and only one current proposer, a call at 120,001 ms can still return No. In the checked example that proposer agrees and the result becomes Yes at 121,950 ms. The earlier low-participation guard takes precedence over expiry. The one millisecond in the formula reflects the strict timeout comparison.

With at least one peer and sufficient participation, 80% agreement after adjusting for a proposing node suffices from 1,951 ms. Sufficient participation means the current count is at least the integer floor of three quarters of the prior count. With no peers, Yes requires both the participation timing guard and elapsed time strictly above 15 seconds.

## From one call to repeated observations

`Polls` describes a hypothetical trace that continues from elapsed time zero with successive observations one to `gap` milliseconds apart. `sample_crossing` proves that a deadline is sampled before the deadline plus `gap`. Under the clock offset and resolution assumptions, `eventually_close` applies this to the open ledger. `eventually_decide` assumes a fixed previous duration. `eventually_yes` assumes participation and adjusted agreement persist after time `s` and proves a Yes observation before `max(1951, s) + gap`. That last result is conditional on continued evaluation, even if an earlier call could have ended the round.

The helpers use unbounded arithmetic with truncation toward zero for the signed half-duration. Correspondence to the implementation assumes the counts, products and times fit their source types. The [caller can defer expiry](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Consensus.h#L1785-L1826) and [can pause or require close-time agreement](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/consensus/Consensus.h#L1438-L1464). [The phase proof](PhaseProgress.md) extends this result to caller policy, bounded sampling and conditional exit. Network delivery, validator behavior and restart conditions remain open.

To replay with Lean 4.19.0, first compile the dependency from the proofs directory.

```sh
cd proofs
cache=$(mktemp -d)
lean --trust=0 -o "$cache/Consensus.olean" Consensus.lean
LEAN_PATH="$cache" lean --trust=0 Progress.lean
```
