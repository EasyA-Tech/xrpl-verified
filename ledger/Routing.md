# Closed-ledger routing for direct XRP Payments

[Routing.lean](proofs/Routing.lean) selects a settlement route from canonical packet bytes, the current model state and eight external observations. [routed_commit](proofs/Routing.lean#L353) proves that an admissible input returns the predicted receipt and produces a [Settlement](Settlement.md) commit exactly when the outer checks accept it. [burn_observed](proofs/Routing.lean#L292) proves that the modeled supply decrease and total receipt fees both equal the predicted burn for this attempt.

## Domain

The scope fixes successful preclaim, a closed ledger, no dry run, no fail-hard or retry flag, and a journal size at most [5,200](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Protocol.h#L56). The journal-size guard and serialized metadata-size checks are separate. The latter can still fail.

[Inputs](proofs/Routing.lean#L181) requires a canonical [eight-field Payment](PaymentPacket.md), sender-paid ordinary sequence, source and authorization premises from [FeeOnly](FeeOnly.md), distinct account keys, an existing receiver without a destination-tag requirement, and balance and supply bounds. The receipt and supply theorems require a canonical initial tree and a reversible account codec. Account keys, signature verification, reserve calculations and deposit preauthorization are policy inputs.

[dispatch](proofs/Routing.lean#L330) decodes the bytes and reads both account records. [dispatch_iff](proofs/Routing.lean#L339) identifies its domain exactly. An unsupported input yields no decision. An in-domain exclusion yields a decision with a reason and no receipt. [runBytes](proofs/Routing.lean#L336) sends the decision to [Settlement.attempt](proofs/Settlement.lean#L37). Its result is [independent of the tentative view](proofs/Routing.lean#L390), because fee-only replacement rebuilds from the original and the other routes ignore that view. This is a mathematical function using classical decisions about the model premises.

## Local result and overrides

[local_code](proofs/Routing.lean#L317) tests funding before permission. The sender must have at least the amount plus the larger of the reserve and fee, measured before fee deduction. Insufficient funds produce 104. Otherwise a pseudo-account destination or denied deposit produces 139. The remaining case produces 0. [step_iff_success](proofs/Routing.lean#L202) proves that 0 is equivalent to successful execution of the modeled payment before outer overrides. [inputs_of_payment](proofs/Routing.lean#L324) derives the premises from any corresponding Pipeline payment, including the [existing witness](PipelineWitness.md).

| Final path | Conditions in order | Final code | Receipt and burn |
| --- | --- | ---: | --- |
| Payment | Local 0, full checks pass, first metadata fits | 0 | Paid, specified fee |
| Persistent fee claim | Local 104 or 139, persistence succeeds, full checks pass, first metadata fits | 104 or 139 | Charged, capped fee |
| Invariant replacement | Eligible local result, soft full-check failure, reset and protocol checks pass, first metadata fits | 147 | Charged, capped fee |
| Oversize replacement | Eligible, full checks allow a first attempt, first metadata too large, reset and protocol checks pass, second metadata fits | 145 | Charged, capped fee |
| Exclusion | Persistence or reset fails, hard full-check or protocol failure, or second metadata too large | −192, −182 or −181 | No receipt, zero burn |

Eligibility means local success or a successful persistence step. The capped fee is the minimum of the sender's original balance and the specified fee. [paid_iff](proofs/Routing.lean#L263), [charged_iff](proofs/Routing.lean#L272) and [exclusion_iff](proofs/Routing.lean#L282) characterize the three settlement effects. The [branch order](proofs/Routing.lean#L72) gives persistence failure first priority on 104 and 139, then hard invariant failure. A reset failure precedes a protocol failure. A second size failure excludes the attempt. The metadata flag only controls whether the successful attempt number is returned.

## Contract correspondence and limits

[all_flags](proofs/Routing.lean#L136) checks all 768 combinations of three local results and eight Boolean observations by Lean kernel reduction. [contract](proofs/Routing.lean#L140) and [paths](proofs/Routing.lean#L150) equate the ordered tests to independently written predicates for code, application, kind, number of apply attempts, returned metadata indicator and the four committing paths. [burn_contract](proofs/Routing.lean#L166) covers arbitrary integer fee and availability values.

The [scalar adapter](machine/operator_apply.cpp.in#L49-L99) and [operator contracts](machine/check_operator_apply.py#L8-L41) give the corresponding observation conventions. Bits 2 and 3 encode soft and hard full-check failures. Bits 6 and 7 encode the two metadata overflows. Bits 8, 9 and 10 encode protocol, reset and persistence failures. Bit 11 controls metadata presence. The same reset and protocol observations apply to each plain reset. Kinds 0, 1, 2 and 3 mean exclusion, payment, persistence and plain replacement respectively. Comparisons with the integer burn use the adapter's decoded fee and spendable values.

The Lean proof compares two Lean definitions. The correspondence to the scalar contracts and source is manual. It does not authenticate the observation inputs, implement all invariants, derive real metadata sizes, prove machine-code refinement or establish reachability of every Boolean combination.

| Release behavior | XRPLF/rippled 3.5.0 |
| --- | --- |
| Native payment and authorization | [Funding, pseudo-accounts and transfer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L804-L876), [authorization without credential IDs](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/helpers/CredentialHelpers.cpp#L371-L431) |
| Result numbers | [Success](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L253), [claim codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L296-L324), [exclusion codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/TER.h#L160-L178) |
| Persistence | [Retry condition](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/tx/applySteps.h#L37-L45), [outer choice](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1717-L1750), [reset and preserved deletion types](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1568-L1635). Neither 104 nor 139 selects any deletion type. |
| Full and protocol checks, fee burn, metadata fallback | [Protocol recheck](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1485-L1499), [outer application](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1761-L1834) |
