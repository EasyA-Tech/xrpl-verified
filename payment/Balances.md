# Checked balance arithmetic in a RISC-V build

The balance-specific [Lean result](PoolRVLedger.lean) connects the [repeated payment model](Series.md) to compiled checked-add and checked-subtract operations. For every series meeting the stated balance and reserve conditions, the compiled fit tests return true and the corresponding values match the mathematical updates. This holds for each step and the net transfer across the series. It includes the four balance changes and the two operations on outstanding token supply.

## What was checked

The reference is the pinned [MathUtilities.h](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/include/xrpl/basics/MathUtilities.h#L12-L42). The release uses these helpers in [XRPAmount.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/XRPAmount.cpp#L12-L38) and [MPTAmount.cpp](https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/src/libxrpl/protocol/MPTAmount.cpp#L12-L38).

1. [entry.cpp](../ledger/machine/entry.cpp) wraps the two helpers to return a fit flag or the value with a zero fallback. [build.sh](../ledger/machine/build.sh) compiled and linked the wrappers for RV64 using Zig 0.17.1. The result matched [entry.elf](../ledger/machine/entry.elf) byte for byte.
2. [check_image.py](check_image.py) validates the image digest and locates each complete function using the ELF symbol table and executable load mapping. All 60 instruction words matched the four Lean lists.
3. [PoolRV](PoolRV.lean) decodes the words into a small RV64 interpreter. The [path proof](PoolRVPath.lean) checks the decoding and proves the taken control flow symbolically. The inputs are in a0 and a1. Returning observes a0. The zero and positive second operands take different branches.
4. [PoolRVBounds](PoolRVBounds.lean) proves that nonnegative inputs whose exact sum or nonnegative difference fits the specified domain take the appropriate paths and return the corresponding signed and unsigned 64-bit value. [PoolRVLedger](PoolRVLedger.lean) derives these conditions from the transfer and supply equations.

## Boundaries

The image contains standalone wrappers. The claim is about those exact bytes under the included instruction semantics. It does not establish that a deployed validator uses that binary, that every caller invokes these operations or that C++ compilation preserves the entire program. The ELF extraction, ABI assumptions and agreement of the instruction model with hardware are outside the Lean proof. The interpreter models only instructions needed here and stops at the return instruction. It omits memory, exceptions, interrupts and caller state. The balance-specific proofs concern nonnegative balance arithmetic. The [signed proof](Signed.md) removes the input restrictions on the four wrappers and the need to initialize the other registers.

The assumptions of the [payment series](Series.md), [posting rules](Posting.md), [saved fills](Fills.md), [offers](Offers.md) and [swap sequence](Sequence.md) still apply. In particular the series concerns a modeled XRP-to-MPT payment path, with separate row projections and supplied market data.

