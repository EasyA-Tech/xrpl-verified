# Liquidity selection and iteration

The [Lean fixture](poolflow-test/PoolFlowFixture.lean) and [C++ adapter](poolflow-test/poolflow.cpp.in) compare the [liquidity selection logic](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/AMMLiquidity.cpp) and iteration context. The [7,240 comparisons](evidence/poolflow.log) produced 2,953 offers, 4,143 empty results and 144 errors at each compiler setting. Ten controlled changes each altered at least one observation.

| Group | Rows | Inputs |
|---|---:|---|
| 1 | 3,584 | Multipath with and without a competing quality |
| 2 | 512 | Maximum size or fallback under varied scales, rounding and fees |
| 3 | 1,728 | Competing prices, tolerance, rule and repricing outcomes |
| 4 | 768 | Use, clear and update combinations near the limit and at zero |
| 5 | 400 | Negative, empty and small reserves |
| 6 | 248 | Iterations 0 through 30 for eight ordered asset kinds |

The test compares customer and pool identifiers, path mode, counter state, offer fields, and two further updates. Balance reads, encoded qualities, proximity and the change-of-price calculation are supplied to both sides. In particular 100 represents the spot price and the adapter injects other quality values. This comparison establishes behavior on those scenarios only. No production transaction is sent.
