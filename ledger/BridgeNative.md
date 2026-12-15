# Comparing native bridge amounts and claim finalization

The [offline comparison](bridge-test/bridge_native.py) ran **12,684 distinct finalizer inputs and 7,760 division inputs** at both `-O0` and `-O2`. Both C++ builds agreed exactly with the [Lean fixture](bridge-test/BridgeFixture.lean). The [recorded report](evidence/bridge.log) pins the input and output digests. These are finite comparisons against extracted code. The [balance and reward proofs](BridgeAmount.md) establish separate properties of the Lean definitions.

## What ran

The runner checks three SHA-256 source digests before inserting complete release sections into a temporary copy of the [C++ adapter](bridge-test/bridge.cpp.in).

| Pinned release section | Observations checked |
|---|---|
| [Native transfer and finalization](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/bridge/XChainBridge.cpp#L355-L744) | The original `transferHelper`, `FinalizeClaimHelperResult` and `finalizeClaimHelper` use the adapter's ledger records, destination checks, inner views and reward arithmetic. The comparison covers each phase status or its absence, aggregate status, success, inner application, claim removal, and the balances, sequences and owner counts at seven account IDs. |
| [STAmount division](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L1219-L1285) | The original `divide` scales the inputs and chooses the large-quotient adjustment. All 7,760 division cases compare to [BridgeShare.divide](proofs/BridgeShare.lean) and direct Python integer division. Counts run from 1 through 257. Cases include boundaries around powers of ten, around the quotient adjustment where it can apply, and up to 10¹⁷ drops, with both MPTokensV2 settings. |
| [TER values](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383) and [classification helpers](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L673-L696) | Signed return codes and success or failure classes are used by the original payment and claim routines. Absent optional phase results appear as 999 in the two adapters. |

The finalizer cases include existing, missing and self destinations, reserve and creation thresholds, required tags, deposit permissions, owner bypass, repeated and missing reward accounts, failed directory removal and both claim-retention policies. In [BridgeFinalize](proofs/BridgeFinalize.lean) the helper can apply the inner sandbox before a later error. The comparison observed 7,052 inner applications, 4,737 claim removals and 3,702 zero aggregate status results. These counts overlap. The caller may discard changes when it decides the outer transaction status.

Three separately compiled controls changed one operation each. Requiring a strict funding surplus instead of allowing equality changed 2,107 outputs. Replacing the inner application disjunction with a conjunction changed 4,768. Increasing the quotient adjustment from five to 150 changed 213. All counts are replay checks for the selected cases.

## Replay

Run from the unpacked package root with Python 3.10 or later, Lean 4.19.0 and a C++23 compiler supporting `unsigned __int128`. The default compiler is `clang++`.

~~~sh
python3 -B bridge-test/bridge_native.py
~~~

The default reads the included source archive and compiles the Lean dependencies in a temporary folder. The optional `--lean-path` argument accepts a directory or search path containing the compiled Lean modules. `--release` accepts a local checkout of the pinned source. `--lean` and `--cxx` select the executables. The default checker runs separately from this comparison.

## Adapter boundary

The simulated ledger uses integer identities, a small map of accounts, one optional claim and a copy of the accounts for the inner sandbox. It supplies rule settings, a seven-drop source reserve, a ten-drop account-creation reserve, preauthorization, directory success, a simple ordinary owner-count decrement and a fixed ledger sequence. Logging has no effect. Unreachable issued-asset operations throw. The tests omit the submitting-account fee override because the finalizer passes an empty option.

The adapter provides native-only amount operations, a 128-bit multiplication and division helper, downward decimal truncation, rounding mode storage and explicit range checks. The release's full Number implementation, serialization, persistent directory mechanics, rule selection, transaction admission and outer publication are outside the comparison. The inputs are synthetic, including helper combinations that a full ledger need never produce.
