# Native XRP Payment fields

[NativeWire.lean](proofs/NativeWire.lean) checks the byte representation of four Payment fields against a manually written model of XRPLF/rippled 3.5.0. The input begins at a known field boundary. The parser consumes the selected field and leaves every subsequent byte untouched.

| Field | Prefix in hex | Payload | Total bytes | Field-level condition |
| --- | --- | --- | ---: | --- |
| Amount | 61 | Eight-byte XRP word | 9 | 1 to 10¹⁷ drops |
| Fee | 68 | Eight-byte XRP word | 9 | 0 to 10¹⁷ drops |
| Account | 81 14 | 20-byte account ID | 22 | Nonzero 160-bit ID |
| Destination | 83 14 | 20-byte account ID | 22 | Nonzero 160-bit ID |

The first byte encodes the field type and ordinal. Hex 14 is the single-byte length for a 20-byte ID. For example, one XRP in the Amount field is `61 40 00 00 00 00 0F 42 40`. The zero Fee field is `68 40 00 00 00 00 00 00 00`. A zero fee meeting these field checks can still fail the transaction fee rules.

## Exact recognition

[`amountField_iff`](proofs/NativeWire.lean#L205) and [`accountField_iff`](proofs/NativeWire.lean#L230) prove both directions for arbitrary input lists. The strict parser returns a particular value and suffix exactly when the value satisfies the field condition and the input is the canonical encoding followed by that suffix. [`amountField_prefix`](proofs/NativeWire.lean#L316), [`accountField_prefix`](proofs/NativeWire.lean#L327) and [`tag_separation`](proofs/NativeWire.lean#L386) exclude alternative field identities, values and suffixes. Inputs shorter than the stated minimum always fail. [`getBE_iff`](proofs/NativeWire.lean#L44) gives the corresponding result for a big-endian unsigned integer of any fixed byte width.

The lower-level decoders preserve distinctions that matter when comparing the model with the release.

- [Raw XRP](proofs/NativeWire.lean#L98) uses the signed range −(2⁶¹−1) to 2⁶¹−1. Bits 63 and 61 must be clear for the native branch. Bit 62 marks nonnegative amounts. The all-zero word would encode negative zero and is rejected. [The mask proof](proofs/NativeWire.lean#L286) covers every 64-bit word. A raw native amount can exceed the network cap. The strict decoder applies the cap and the field’s sign check. Issued-currency and multi-purpose token branches are outside this decoder.
- [Raw accounts](proofs/NativeWire.lean#L136) accept either a zero-length default account or a 20-byte populated account. An explicitly encoded all-zero ID keeps its populated status. Collapsing both cases to the same numeric zero would erase information. [The strict checks](proofs/NativeWire.lean#L353-L364) exclude both forms for Account and Destination.

## Source correspondence

| Subject | Release definitions |
| --- | --- |
| Field tags | [Type codes](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SField.h#L53-L55), [amount ordinals](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L255-L262), [account ordinals](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/detail/sfields.macro#L343-L345) and [prefix model](proofs/Codec.lean) |
| Big-endian words | [add64](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/Serializer.h#L180-L195) and [get64](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/Serializer.cpp#L409-L421) |
| Native XRP | [Masks and cap](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L69-L76), [decoding](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L114-L149), [encoding](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAmount.cpp#L737-L761) and [isLegalNet](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/STAmount.h#L615-L619) |
| Account ID | [AccountID](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/AccountID.h#L34), [STAccount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAccount.cpp#L28-L50) and [serialization and equality](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/STAccount.cpp#L71-L95) |
| Selected preflight guards | [Source and fee](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/Transactor.cpp#L308-L321), [fee limit](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/protocol/SystemParameters.h#L31-L42), [destination and transfer amount](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/tx/transactors/payment/Payment.cpp#L171-L197) |

The model combines decoding with selected preflight guards. It assumes the stated field boundary and the big-endian interpretation of the account bytes. It does not prove C++ memory behavior, exception handling, full transaction admission, signature validity, reserve sufficiency or settlement. Use the package verifier to compile [Codec.lean](proofs/Codec.lean) first and replay the dependent module.
