# From saved fills to balance changes

The added Lean model connects the [single-pool payment replay](Fills.md) to the existing XRP and MPT endpoint models. It checks the quantities on both sides of the transfer. The modeled roles are a payer sending XRP, one pool receiving XRP and supplying MPT, and a recipient receiving MPT. This is a proposed composition of the existing endpoint primitives. Its correspondence to the full transaction implementation remains unproved.

## What Lean proves

[PoolPostPayment.settled](PoolPostPayment.lean) proves that when the composition succeeds, the flow result has code zero, every fill has a continuous reserve update and the pool rows agree with the final replayed reserves. If the published amounts are X drops paid and Y token units delivered, the payer loses exactly X, the pool gains X drops, the pool loses exactly Y token units and the recipient gains Y. The reserve product does not decrease. It rises strictly when both the input and the pool fee are positive.

[PoolPostRows](PoolPostRows.lean) proves the exact effects of the endpoint calls. The XRP source must have enough available funds to send the full amount. The token side uses a redemption followed by issuance of the same amount against the reduced outstanding supply. The receiver is an existing modeled holder. Outstanding supply and its maximum field are unchanged. [PoolPostPayment.conserved](PoolPostPayment.lean) covers all outcomes of this composition, including rejected edits. Returning the original rows on failure is the explicit commit rule.

## Evaluated example

The [Lean example](PoolPostExample.lean) uses two fills, with 100 drops sent on each pass and 90 then 75 token units delivered. Balances below are in raw units.

| Quantity | Before | After |
|---|---:|---:|
| Payer XRP | 500 | 300 |
| Pool XRP | 1,000 | 1,200 |
| Pool MPT | 1,000 | 835 |
| Receiver MPT | 200 | 365 |
| MPT outstanding | 1,200 | 1,200 |
| Pool reserve product | 1,000,000 | 1,002,000 |

The same example checks four unsuccessful cases. A payer with only 199 drops cannot fund 200. A missing issuance maximum prevents the token edit. A second quote using 90 units again fails the continuous replay. A request for 166 units falls short. Each leaves the starting rows intact.

## Assumptions and boundaries

The [arithmetic](Sequence.md), [offer](Offers.md) and [replay](Fills.md) conditions apply. For an actual settlement interpretation, the starting rows, asset identities, pool, endpoint roles and reported market facts must describe the same payment. Roles are separate projections. The replay recomputes offers but cannot authenticate these inputs. It composes one combined debit and credit per asset at payment level. It does not prove equivalence to per-step hook order or the balance changes in a stored ledger.

The XRP calls reuse the [endpoint model](../ledger/proofs/XrpEndpointSend.lean), including the sandbox view and reserve rules, with zero owner adjustment. Credits are mathematical natural numbers. No general machine-width proof for this composition is asserted. Token edits use the existing MPT V2 endpoint send model under an equal-amount, no-transfer-charge assumption. Account creation, transfer permissions, transfer charges, other routes, network fee burning and physical database writes are outside these equations. The XRP conservation result concerns the exchange leg only.

