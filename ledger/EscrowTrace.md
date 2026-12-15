# Escrow conservation and single use

[EscrowTrace.lean](proofs/EscrowTrace.lean) composes the native operations in [EscrowLedger](EscrowLedger.md) over arbitrary finite lists. A `Scheme` supplies separate index and fingerprint hashes. A `Roster` contains duplicate-free account and escrow-key lists.

## What is conserved

`supply` sums watched account balances and the amounts of watched live XRP escrows. This counts a [new lock](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCreate.cpp#L419-L441) once when it leaves the creator’s account, then counts it in a recipient or creator account after [finish](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L428-L433) or [cancellation](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L124-L128).

`whole_trace` proves this sum stays unchanged and preserves `consistent` for all covered operations. It also applies to failed attempts and self-escrows. The principal premises are as follows.

1. Each initial live escrow has a bounded [creator and sequence reference](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Indexes.cpp#L431-L435) that derives its key, a matching sequence field if stored, a positive native amount and an existing creator account.
2. New creation references also fit their widths. Each successful creation uses an empty slot and the roster includes its key and creator.
3. Each successful terminal action names a watched escrow key and its credited party is watched. `payee_exists` derives presence of that account from consistency and the successful gates.

The theorem concerns escrow effects only. Fees, other transaction types and common ledger processing would require additional accounting terms. `consistent` omits the global relationship between directory occupancy and owner counts. The reserve interpretation assumes correct initial owner counts and headroom for every increment.

## Identity and terminal operations

- `read_owner` ties a successful reference lookup to the recorded creator even if the sequence field is absent. It requires local collision freedom and bounded reference components. The invariant tracks the original sequence as a witness without requiring that field in the ledger.
- `single_use` proves that after any successful finish or refund, every later attempt at the same key fails as long as no creation targets it in between. Other keys may be used freely. [Successful finish](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowFinish.cpp#L475-L485) and [successful cancel](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/escrow/EscrowCancel.cpp#L167-L176) both remove the object.
- `cancel_after_create` proves that a successful creation followed by immediate invocation of cancellation with a sufficiently late parent time returns the exact initial projected ledger. The object slot and both relevant directory slots must originally be empty. Ledger history, fees and sequence advancement lie outside this equality.

## Examples and integration

The checked synthetic examples lock 80 drops against a creator balance of 200 and a post-lock reserve of 120. The fixture permits creation at parent time 10 equal to FinishAfter. A finish at 10 fails. A malformed fulfillment at 11 returns -299 with cleanup enabled, and a well-formed mismatch returns 146. A valid finish at 20 equal to CancelAfter credits the recipient and excludes a later refund. On the alternative branch, cancellation opens at 21 and refunds the full 80. A self-escrow example restores both balance and owner count. The fixture uses synthetic hashes and ledger rows, with no cryptographic or network claim.

Load `EscrowCondition`, `EscrowRules`, `EscrowLedger` and `EscrowTrace` in that order. Use `run` for a typed action and `final` for a list. Use `whole_trace` for asset totals, `single_use` for exclusivity and `cancel_after_create` for restoration. Cryptographic inputs and common transaction admission are external.
