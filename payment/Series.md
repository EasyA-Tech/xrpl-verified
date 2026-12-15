# Repeated payments and 64-bit balances

The [payment series proof](PoolPostSeries.lean) covers every finite sequence of modeled payment attempts against the same balance rows. In this model a failed check leaves the rows unchanged and adds zero to the cumulative payment. Each successful posting has to pass the [offer](Offers.md), [fill replay](Fills.md) and [endpoint checks](Posting.md). The [swap arithmetic proof](Sequence.md) gives the underlying product inequality.

## Starting conditions

The two XRP balances together cannot exceed 100,000,000,000,000,000 drops, the [native amount ceiling](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L72). The pool and recipient token holdings together must be covered by the outstanding supply. Outstanding supply must fit the configured issuance maximum. For this bound the model uses the [MPT limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L300) of 2^63 − 1 if the maximum is absent. Posting still requires a usable issuance. Both pool reserves start positive.

## What follows

* At each step both reserves stay positive. Neither total balance changes, the outstanding supply and maximum are unchanged, and the reserve product cannot decrease. A posted positive payment at a positive pool fee gives a strict increase over the series.
* The cumulative payment cannot exceed the initial payer XRP balance. The cumulative token output is strictly below the initial pool token balance.
* [PoolPostWords](PoolPostWords.lean) uses Lean's 64-bit vectors to check the four balance updates and the intermediate token redemption and issuance totals. Both signed and unsigned interpretations agree with the mathematical result. This holds per posting and for the corresponding net change. The proof covers the specified balance arithmetic only. It does not apply blanket 64-bit bounds to products, decimal intermediates, hook tables or arbitrary C++ execution.

The same row identities must be used throughout to interpret these results as a real account history. The market and flow observations remain supplied inputs. The series is a composition of the earlier model, with the same exclusions for external transfers, charges, network fees, persistence and wider protocol behavior.

## Worked sequence

The [evaluated instance](PoolPostSeriesExample.lean) starts with 500 drops held by the payer, 1,000 drops and 1,000 token units in the pool, and 200 units held by the recipient.

| Attempt | Drops posted | Token units posted | Pool balances after the attempt |
|---|---:|---:|---|
| Two matching fills | 200 | 165 | 1,200 and 835 |
| Repeat the previous quotes after reserves changed | 0 | 0 | 1,200 and 835 |
| Fresh quote | 100 | 63 | 1,300 and 772 |

The payer ends with 200 drops. The recipient ends with 428 token units. The outstanding supply remains 1,200. The second row is a synthetic mismatch of observations with the current reserves.

