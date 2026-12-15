# Signature and local-check cache

[FlightValidity.lean](proofs/FlightValidity.lean) refines the validity input used by [common preflight](CommonFlight.md). For one transaction ID, `evaluate` models the returned validity and the six relevant flag bits after a single [checkValidity call](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/apply.cpp#L61-L138) in rippled 3.5.0. `check` returns the classification alone. The fresh signature and local-check results are independent Boolean inputs.

## Decision and writes

An inner transaction reaching this function sets the ordinary signature-bad bit and returns SigBad. The common preflight's own inner-batch path makes its decision before calling this function. For ordinary calls, the [old-prefix pair of bits](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/apply.cpp#L27-L57) is selected exactly when fixCleanup3_4_0 is disabled and either a sponsor or counterparty signature field is present. A bad bit takes precedence over a good bit. If neither is set, the fresh outcome sets the corresponding bit. Only a good signature reaches the analogous local check.

`result` proves exactly when the classification differs from SigBad. `complete` adds the condition for Valid. A local failure with a good signature yields SigGoodOnly, which [preflight2](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L386-L400) accepts at this stage. `repeat_result` proves the same call repeated on its own resulting observations returns the same classification and leaves the same flags. These statements cover arbitrary starting bits, including simultaneous bad and good bits.

## Connection to other proofs

`refines` projects the four signature bits to the [two-slot Signing model](proofs/Signing.lean) with bad-bit precedence. The projected outcome and updated cache agree with `Signing.check` when the selected slot and fresh verdict agree and the transaction is ordinary. `sound_step` then preserves cache soundness and returns the fresh decision from an initially sound projected cache.

For a [direct payment](PaymentPacket.md), there is no sponsor signature. The caller also supplies the absence of a counterparty signature. `invoke_payment` proves the exact common preflight condition including the ordinary cache test. `direct_fresh` reduces this to the fresh signature decision if any set ordinary signature bits agree with that decision. `empty_sound` proves that no ordinary bits set is sufficient for this premise. The assertion of coherence is necessary to interpret a cached verdict as a fresh check.

The model assumes one stable ID, [set-only writes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/core/HashRouter.h#L145-L151) and no concurrent changes, expiration or collisions during the modeled calls. It excludes other router flags, diagnostic strings, cryptographic computation, local rule extraction and [forced validity writes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/apply.cpp#L140-L170). Calling contexts must justify coherence independently. No result here establishes that a node actually verified a signature.
