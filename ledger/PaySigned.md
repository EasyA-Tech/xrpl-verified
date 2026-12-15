# Signed direct payments through invariant routing

[PaySigned.lean](proofs/PaySigned.lean) joins the [fresh validation checks](Validation.md) to [PayBlock.Certified](proofs/PayBlock.lean) for a single direct XRP Payment in a closed child ledger. **A valid, funded signature can precede a fee-only result in this model.** The theorem specifies which account writes survive, which result appears in metadata, and how those results relate to the payment adapter outputs.

## Exact acceptance

`PaySigned.check` loads the parent history rows, calls [Validation.select](proofs/Validation.lean) once, runs [PayExecute.route](proofs/PayExecute.lean) on the selected packet and account rows, and sends its retained receipt and result code to [SkipClose.build](proofs/SkipClose.lean). The caller supplies no result code, invariant votes or reset decision.

- `refinement` holds for every input. The checker returns a particular list of marks and block exactly when `PayLedger.build` returns that pair and the unique valid packet represented by the input satisfies [ValidatedClose.Eligible](proofs/ValidatedClose.lean).
- `check_iff` replaces the builder equality with `PayBlock.Certified` given a canonical starting tree and `HistoryPayment.Apart`. This separation premise requires the recent key and any due historical page key to differ from every modeled account key at that height.
- `exists_iff` and `rejected` characterize whether any result exists under the same premises. Failure is exactly history load failure or validation selection failure. A retained fee claim counts as a returned child. The optional result does not classify arbitrary transaction rejection codes.
- `result_iff` binds the fee policy, packet, two original accounts, eligibility, tentative results, retained effects, history reads and update openings to the same witnesses. `signed_iff` specializes the configuration to [SignedClose](proofs/SignedClose.lean) and includes account derivation and the `Signed` predicate for that packet.

The packet grammar omits NetworkID, so [the additional checks](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L67-L152) require a network ID at most 1,024 and a nonzero transaction ID. When fixCleanup3_5_0 is active, an Ed25519 key must avoid the [weak-point list](FlightKey.md) and have reduced encoded coordinate. `wrong_network` requires no tree assumptions. [Signature selection](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/PublicKey.cpp#L263-L326) enforces the modeled encoding tests and passes the signing bytes to the supplied Ed25519 predicate or the SHA-512Half digest to the supplied secp256k1 predicate. Curve verification and account derivation remain external functions. A generic configuration may supply a different verification predicate.

## Eleven adapter formulas

The fields of `Initial` describe the successful tentative native transfer before [the first invariant check](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1764-L1779). These equations cover the [generated bit-vector functions](proofs/PaymentTerms.lean), using the [observation words](proofs/PaymentWord.lean) and [native arithmetic](proofs/NativeResult.lean) for the exact selected packet. The [ELF comparisons](Implementation.md) are separate solver checks with their own translation and ABI assumptions.

| Functions | Proven output on this profile |
|---|---|
| `features`, `flag_mask` | Extra features pass and the mask equals the non-batch payment mask widened to 64 bits |
| `flight`, `claim` | Successful payment-specific checks under the restricted observations |
| `single`, `deposit` | Successful master-key authorization and a successful deposit check when the native branch requires it |
| `native_code`, `native_auth` | Initial result zero, and authorization called exactly when the amount or old destination balance exceeds the base reserve |
| `native_src`, `native_dst`, `native_password` | Signed 64-bit tentative sender and receiver balances and the destination password-spent bit after the [native transfer](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L828-L876) |

`Retained` relates those outputs to actual account reads and the decoded metadata for the transaction at index zero. Let `S` and `D` be the signed tentative source and destination outputs and `A` the payment amount. Both outcomes advance the sender sequence and burn exactly the authorized fee.

| Disposition | Stored balances | Destination | Metadata result and modified accounts |
|---|---|---|---|
| Full transfer | `S` and `D` | Password-spent bit equals the adapter output | Native code 0, two accounts |
| Protocol-only reset | `S + A` and `D − A` | Entire original row, including the old password-spent bit | Code 147, one account |

Because `A` is positive, equality between the stored destination balance and the tentative output characterizes the full transfer. [Reset and protocol-only rechecking](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L1484-L1500) follow a failed full pass. In this required-fields-only model the exact condition is SingleAssetVault enforcement and destination sequence zero. [The invariant](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/invariants/InvariantCheck.cpp#L1127-L1213) examines zero-sequence accounts even without a pseudo-account discriminator. The direct native payment guard checks for a discriminator. The disabled case assumes a normal return past the source assertion. No theorem asserts that a zero-sequence ordinary destination arises in a valid network history.

`differs_iff` identifies all differences from the earlier `ValidatedClose.check` on canonical, separated inputs. They require loaded history, ordinary admission, eligibility and the same reset condition. `prior_signed` starts with an earlier signed success and proves equality of both marks and block exactly when enforcement is off or the destination sequence is nonzero. In that case the earlier account and packet witnesses also satisfy the new result.

## Executable replay

[PaySignedFast.lean](proofs/PaySignedFast.lean) materializes the two account keys and base reads used by the invariant pass. It delegates other reads to the same base. `check_eq`, `next_eq` and `run_eq` prove equality including failed returns, without canonicality or disjointness assumptions. `run_iff` inherits the [path theorem](proofs/PayPath.lean) under canonicality and separation for all heights in range. The path wrapper separately decodes the packet and schedule for its returned child record.

[PaySignedFixture.lean](tools/codec/PaySignedFixture.lean) executes three two-packet traces at network 1,024 from a synthetic height-255 snapshot. The parent has two accounts, 254 synthetic recent hashes and a drops-format fee row whose base reserve of 1,000,000 overrides the inherited 3,000,001. Each step uses the preceding state, schedule and header. The first child appends hash 255. The second appends hash 256 and creates its [historical page](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/ledger/Ledger.cpp#L899-L968). The recent list reaches 256 entries. Each child includes one packet at transaction index zero and burns 12 drops.

| Destination sequence | SingleAssetVault per child | Results | Final sender and recipient in drops |
|---:|---|---|---:|
| 3 | on, on | 0, 0 | 2,949,976 and 3,050,000 |
| 0 | off, on | 0, 147 | 2,999,976 and 3,000,000 |
| 0 | on, on | 147, 147 | 3,999,976 and 2,000,000 |

At each starting, intermediate and final tree the fixture checks that exactly two accounts decode, their computed total matches the header, and the positive-sequence scan agrees with the chosen initial sequence. It also checks the accumulated burn across both children. The fixture checks balances, sequence, retained recipient bytes after reset, fee schedule, history bytes, metadata and framed leaf, header links, roots and final supply of 5,999,976. It compares the second child with the old validator for the ordinary and mixed traces. Negative cases cover network 1,025, a mismatched signature, disabled fee format, a wrong parent digest, stale history, an early packet and two replays after fee claims. The Ed25519 callback accepts exactly the two public tuples used by [the Node interoperability test](tools/codec/account.cjs). No secp256k1 execution is exercised. The fixture uses shared Lean codec and hash functions and supplies no kernel proof of global key separation.

After compiling all proof modules, set `LEAN_PATH` to their absolute build directory. From the package root run

```sh
lean --trust=0 -DwarningAsError=true tools/codec/PaySignedFixture.lean
```

The expected output is `PASS PaySigned 3 traces 6 children 3 paid 3 fee-only 8 rejected`.

Scope remains the eight-field signed packet, existing required-field AccountRoots, ordinary sender-paid sequence, fixed rules within each child, fresh signature validity with successful local checks, empty local transaction set, closed view and normal-returning protocol callbacks. Timing and per-child rule sets are supplied. The model does not establish amendment activation history, a production ledger's reachability, general signature correctness, arbitrary failure handling, database durability or consensus finality.
