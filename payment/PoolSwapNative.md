# Automated market maker swap arithmetic

The [offline runner](poolswap-test/poolswap_native.py) compared [PoolSwap](PoolSwap.lean) with the release [swap operations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/ledger/helpers/AMMHelpers.h#L395-L501). The [Lean fixture](poolswap-test/PoolSwapFixture.lean) and [C++ adapter](poolswap-test/poolswap.cpp.in) agreed on **49,864 cases** at both `-O0` and `-O2`. They compare a raw signed mantissa and exponent or a runtime error. The [log](evidence/poolswap.log) records hashes, counts, scale differences and thirteen negative controls.

| Operation | Cases | Inputs |
|---|---:|---|
| Exact input | 21,012 | Eight ordered asset kinds, fee from zero to 1,000, small, boundary and generated balances |
| Exact output | 21,012 | Same asset kinds, including requested output equal to or above the reserve |
| Initial scale | 784 | Multiply by 5 ÷ 20,000, with upward integral conversion |
| Maximum scale | 784 | Multiply by 99%, with downward integral conversion |
| Sequence scale | 6,272 | Eight Fibonacci multipliers and all ambient rounding modes |

## Scale sensitivity

The replay includes four Number mantissa scales for each input. There were 2,835 groups with a difference across scales. In one exact-input MPT example, the input reserve was 1, the output reserve was 9,223,372,036,854,775,806, the input amount was 9,223,372,036,854,775,807 and the fee was zero. The resulting output depended on the scale.

| Scale | Output units |
|---|---:|
| Small | 9,223,372,036,854,774,000 |
| LargeLegacy | 9,223,372,036,854,775,804 |
| Large320 | 9,223,372,036,854,775,804 |
| Large330 | 9,223,372,036,854,775,805 |

The example exercises arithmetic only. No assumption is made about whether such a swap could be executed with a real issuance and funded accounts.

## Source and limits

The runner checks fifteen source hashes. It uses [getFee](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AMMCore.h#L91-L95), the [typed conversions](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AmountConversions.h#L152-L216), [asset selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AmountConversions.h#L224-L249), [Number](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/basics/Number.cpp#L6-L1686), [IOUAmount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/IOUAmount.cpp#L22-L90), [XRPAmount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XRPAmount.cpp#L12-L52), [MPTAmount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/MPTAmount.cpp#L12-L68) and [checked integer operations](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L12-L65). Inputs span XRP, MPT and IOU, excluding pairs of two XRP amounts. The guard for checked integral overflow is enabled. The runner checks restoration of the caller's rounding mode on success and after exceptions. The replay also recorded 176 swap errors and 964 scaling errors, each represented by an absent Lean result.

The adapter supplies type tags, derived operators, exception and assertion helpers, and the needed minimal asset shapes. Only the concrete typed amount branches run. The three scaling tests instantiate the expressions used by [liquidity generation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/AMMLiquidity.cpp#L62-L108) with a fresh initial multiplier for each configured scale. The initial rate is exactly 0.00025 in each profile. This test leaves static initialization timing, real ledger selection of scale, offer scheduling, balance writes, transaction outcomes and universal C++ equivalence outside its scope.

## Negative controls

Each temporary build changes one calculation. The runner requires the exact discrepancy count.

| Change | Results changed |
|---|---:|
| Drop the fee | 8,978 |
| Round the exact-input product downward | 1,719 |
| Round the exact-input denominator upward | 1,596 |
| Round the exact-input ratio downward | 2,286 |
| Convert exact-input output upward | 6,085 |
| Round the exact-output product downward | 1,552 |
| Round the reserve difference upward | 1,079 |
| Return zero for exhausted output reserve | 12,112 |
| Round exact-output ratio downward | 2,294 |
| Skip division by the fee multiplier | 3,393 |
| Convert the required input downward | 3,621 |
| Ignore the requested conversion mode | 405 |
| Round ties up | 19 |

## Replay

From the package root use Python 3.10+, Lean 4.19.0 and a C++23 compiler supporting `__uint128_t`.

```sh
python3 poolswap-test/poolswap_native.py
```

The default invocation reads the packaged source archive and builds the Lean imports in a temporary directory with zero trust and warnings treated as errors. Use `--release /path/to/rippled` for a pinned checkout or `--lean-path /path/to/modules` to reuse compiled imports. The options `--lean` and `--cxx` select executables.
