"""Check the release inputs used for invariant slots 31 through 33."""
from hashlib import sha256
from pathlib import Path
import re
import sys


def check(value, label):
    if not value:
        raise SystemExit("Source mismatch for " + label)


def main(root):
    inv = root / "src/libxrpl/tx/invariants"
    protocol = root / "include/xrpl/protocol"
    for file, expected in {
        "SponsorshipInvariant.cpp": "f99ee415eeba2ccbe7e60b9a8dca88bd5d85bd4c3116dc5f6074868c67be9bee",
        "CosignerInvariant.cpp": "ad0d71d934d5328cb620326ee351a9965da2ab57da4b554046e73609beef1412",
    }.items():
        check(sha256((inv / file).read_bytes()).hexdigest() == expected, file)
    source = (root / "include/xrpl/tx/invariants/InvariantCheck.h").read_text()
    declaration = source.split("using InvariantChecks = std::tuple<", 1)[1].split(">;", 1)[0]
    checks = [c.strip() for c in declaration.split(",")]
    check(checks[30:] == ["ValidTransactionProposal", "SponsorshipOwnerCountsMatch",
                          "SponsorshipAccountCountMatchesField"], "invariant order")
    for file, macro, expected in [
        ("ledger_entries", "LEDGER_ENTRY", {"ltSIGNER_LIST": 83, "ltTICKET": 84,
            "ltACCOUNT_ROOT": 97, "ltRIPPLE_STATE": 114, "ltESCROW": 117, "ltORACLE": 128,
            "ltVAULT": 132, "ltTRANSACTION_PROPOSAL": 145}),
        ("transactions", "TRANSACTION", {"ttBATCH": 71, "ttSPONSORSHIP_TRANSFER": 90,
            "ttTRANSACTION_PROPOSAL_CREATE": 95, "ttTRANSACTION_PROPOSAL_CANCEL": 94}),
    ]:
        text = (protocol / "detail" / (file + ".macro")).read_text()
        for tag, number in expected.items():
            hits = re.findall(r"^" + macro + r"\(" + tag + r",\s*(\w+),", text, re.M)
            check([int(s, 0) for s in hits] == [number], tag)
    for file, fragment in [
        ("LedgerFormats.h", "LSF_FLAG(lsfOneOwnerCount, 0x00010000)"),
        ("STTx.h", "kMaxMultiSigners = 32;"),
        ("Protocol.h", "kMaxBatchTxCount = 8;"),
        ("Protocol.h", "kMaxBatchSigners = kMaxBatchTxCount * 3;"),
    ]:
        check(fragment in (protocol / file).read_text(), fragment)
    print("Checked invariant slots 31-33, two source hashes, twelve tags and four constants.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: sponsor_sources.py PATH_TO_RIPPLED")
    main(Path(sys.argv[1]))
