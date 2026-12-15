# Checking a payment against a single pool

The [replay](PoolFillReplay.lean) takes every saved fill of the integral payment model, oldest first. It recomputes each exact-input quote against the reserves left by the previous fill. It requires the reported input and output to match. This removes the need for a separate list of which fills used the pool in the special case where the entire payment goes through one pool in one direction.

## What the checker proves

For every successful modeled payment accepted by this replay, [PoolFillPublish.publish](PoolFillPublish.lean) proves that the ending input reserve equals the starting input reserve plus the published payment input. The ending output reserve plus the published payment output equals the starting output reserve. Both reserves stay positive. The product cannot decrease and increases strictly for a positive payment input with a positive fee. Each saved fill passes the modeled reserve check against the immediately preceding balances. The payment has at most 30 such fills.

[PoolFillTotals](PoolFillTotals.lean) proves that the integral flow engine totals equal the sum of its saved fills, including when the engine stops early. For a failed payment the modeled published view returns to its base and the added settlement function returns the starting reserves by definition. A failed payment can still carry diagnostic amounts. An inconsistent successful trace instead returns no checked reserve pair.

## Worked examples

[PoolFillExample](PoolFillExample.lean) supplies synthetic market responses for two passes with a cap of 200 drops, starting reserves of 1,000 drops and 1,000 MPT units, and a 1% pool fee. The replay computes the offer and input limit independently of those responses. Each pass spends 100 drops.

| Requested output | Reported outputs | Engine result | Replay result |
|---:|---|---|---|
| 165 | 90 then 75 | Success | Ending reserves 1,200 and 835 |
| 180 | 90 then 90 | Success with the supplied responses | No checked reserves because the second quote does not match |
| 166 | 90 then 75 | Short payment | Original view and reserves |

These are tests of the model and the additional checker. The engine consumes supplied responses by design. They do not demonstrate behavior on a live network.

## Assumptions and exclusions

The checker represents one exact-input AMM use for each successful saved fill, with the same pool, fee, asset orientation and config. It uses integral kinds, single-path requests, positive reserve and trade amounts, and large320 or large330 arithmetic. Given input reserve A, output reserve B, input X and fee t per 100,000, the bounds are t ≤ 1,000, (A + X) × B < 10^18 and X × (100,000 − t) < 10^18. Empty traces leave positive initial balances unchanged.

The caller supplies the starting reserves, pool facts, book quality and engine observations. A passing replay establishes consistency with the supplied single-pool interpretation. It cannot prove the real route used only that pool or authenticate starting balances. No theorem here equates the additional checker to the C++ engine, proves persistent ledger writes or covers arbitrary routes. See the [offer results](Offers.md) and [arithmetic results](Sequence.md) for the underlying proofs.

