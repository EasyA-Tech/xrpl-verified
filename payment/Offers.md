# Exact-input offers in the integral payment model

The new result connects the decimal AMM quote, the single-path offer limit and the product check used for offer consumption.

## Result

For a single-path offer whose exact-input limit returns a pair accepted by the modeled consumption check, [PoolOfferCertified.reprice](PoolOfferCertified.lean) proves all of the following within the domain below.

* The pair spends exactly the cap and delivers the output of the executable decimal exact-input swap. The output is strictly smaller than the starting output reserve.
* The modeled reserve update returns the input reserve plus the cap and the output reserve minus the delivered amount. Their mathematical product cannot decrease. A positive fee implies a strict increase.
* The [decimal product comparison](PoolOfferProduct.lean) also reports no decline. The invariant check succeeds directly, without relying on the relative-distance allowance in [AMMOffer.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/paths/AMMOffer.cpp#L107-L155).

The theorem requires integral asset kinds, a single-path offer, positive reserves A and B, positive input cap X, fee t between 0 and 1,000 per 100,000, and one of the large320 and large330 scales. Here (A + X) × B must be less than 10^18 so that the products before and after the trade fit exactly. X × (100,000 − t) must also be less than 10^18. These limits are sufficient conditions. The proof covers every ambient rounding mode in this domain.

## Payment connection

[PoolPaymentCheck.payment](PoolPaymentCheck.lean) takes the saved fills of a modeled payment execution. For each reported use it checks the actual offer selection, input limit and successful consumption in the replay context. Assuming the supplied uses meet those criteria and the size and mode conditions, every reported use satisfies the reserve and invariant results above. At most 30 saved fills contain reported AMM uses.

This is conditional on supplied evidence. A fill can have multiple reported uses, and an empty list reports none. The theorem does not prove that those reports fully describe the real ledger, that the balances are continuous across fills, or that arbitrary reported amounts match the engine totals. It does not cover multipath ceilings, IOU assets, exact-output offers or persistent ledger writes.

[PoolPaymentSample](PoolPaymentSample.lean) supplies a nonempty case. Its quote callback executes offer generation, limit, consumption and invariant checking. With one path, synthetic reserves of 1,000 drops and 1,000 MPT units, and a fee of 1%, it generates a quote for 100 drops in and 90 units out. Lean checks the saved fill, totals and reserve update to 1,100 and 910. The product rises from 1,000,000 to 1,001,000. This is a modeled example with supplied market and view data.

