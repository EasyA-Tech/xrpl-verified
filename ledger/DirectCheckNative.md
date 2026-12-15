# Direct trust-line step comparison

The [offline runner](directcheck-test/directcheck_native.py) compares [RouteDirect](proofs/RouteDirect.lean) and the [freeze model](proofs/XrpEndpoint.lean) with the pinned release. The [Lean fixture](directcheck-test/DirectCheckFixture.lean) and [C++ adapter](directcheck-test/directcheck.cpp.in) agreed for **50,486 synthetic cases** at both `-O0` and `-O2`. The [log](evidence/directcheck.log) includes case and result hashes, counts and 17 negative controls.

| Group | Cases | Compared behavior |
|---|---:|---|
| Shape | 3,840 | Account presence and order, previous step, seen issues and mode |
| Freeze | 32,768 | Both orders, step position, destination and line presence, freeze flags, AMM lookup, LP freeze and transfer |
| NoRipple | 4,608 | Incoming and outgoing line presence, both sides of both lines, direct and MPT predecessors |
| Authorization | 5,760 | Source requirement, low and high authorization, raw balance zero and prior book |
| Credit | 630 | Positive, zero and negative balances, debt below, equal to or above limit |
| LP authorization | 2,880 | Cleanup amendment, AMM direction, holder authorization, absent line, duplicates and transfer priority |

## What matched

The [factory and payment equality helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L929-L973) yielded 3,904 payment steps, 6,758 crossing steps under buy inputs and 2,662 under sell inputs. Both crossing modes build the same class. The [common checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L823-L925) run before [payment or crossing admission](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L419-L474). The test compares the returned code, whether construction succeeded, account pair and both seen sets. It distinguishes 444 cases that inserted the source before finding a duplicate destination and 7,906 failures after inserting both.

The [freeze helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StepChecks.h#L18-L67) and [NoRipple helper](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/StepChecks.h#L69-L95) run on typed account and line reads. A separate comparison also evaluates NoRipple independently of earlier rejections. In the dedicated group, missing lines caused 3,456 rejections. With both lines present, 288 attempts failed for NoRipple and 864 passed. The selected flags depend independently on the current account's order relative to its predecessor and successor.

## Assumptions

The runner pins five files. It extracts the release check bodies, factory, relevant [class declarations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/DirectStep.cpp#L39-L339), [ledger flags](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/LedgerFormats.h#L140-L171), [crossing modes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/paths/detail/Steps.h#L41) and [result codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L22-L383). It omits execution-only methods and uses a reduced base-step interface. Prior book outputs are issued currencies. Account IDs and currency are integer tags. The fixture supplies a consistent outgoing line for freeze, NoRipple and payment checks.

The balance field's zero test and the results of `creditBalance` and `creditLimit` are independent observations. Small signed integers exercise the order and negation comparisons. LP freeze, transfer and authorization results are supplied, including distinct authorization codes for opposite holder and issuer assignments. The adapter checks argument order. Some cases intentionally enter branches diagnosed as unreachable, including a marked book output without a predecessor. These inputs need not correspond to possible ledger states. This finite check covers admission only. It leaves decimal IOU arithmetic, movement, side effects and the correctness of the observed ledger helpers open.

## Negative controls

Each temporary build changes one branch or calculation. The runner requires the exact discrepancy count.

| Change | Results changed |
|---|---:|
| Reject descending account IDs | 24,091 |
| Check freezes even for a sole step | 6,572 |
| Reverse the normal freeze side | 1,128 |
| Ignore deep freeze | 3,384 |
| Ignore LP transfer permission | 6,300 |
| Reverse the incoming NoRipple side | 288 |
| Reverse the outgoing NoRipple side | 288 |
| Reject when either selected side sets NoRipple | 576 |
| Allow a different preceding book output | 48 |
| Insert the source issue into the destination set | 21,674 |
| Disable the cleanup authorization check | 192 |
| Always treat the source as the holder | 144 |
| Reverse the authorization side | 240 |
| Require authorization even for a nonzero balance | 240 |
| Reverse the NoRipple side after a book | 504 |
| Allow debt equal to the credit limit | 422 |
| Use payment rules in both crossing modes | 9,420 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler.

```sh
python3 directcheck-test/directcheck_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
