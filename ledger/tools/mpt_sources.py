"""Audit the two MPT invariant sources and the full privilege table."""
from hashlib import sha256
from pathlib import Path
import re
import sys


def require(ok, description):
    if not ok:
        raise SystemExit("Source mismatch for " + description)


def flat(path):
    return re.sub(r"//[^\n]*|/\*.*?\*/", "", path.read_text(), flags=re.S)


def extract(root):
    names = {}
    for path, expected in [
        ("src/libxrpl/tx/invariants/MPTInvariant.cpp",
         "eb1adc7b2aa29acddff5446f94acba2157a897217be144510bb93a1158432be7"),
        ("include/xrpl/tx/invariants/MPTInvariant.h",
         "2e2447b530e25d4a8a4712e3674ddc86e687655e9ec7b77f19075154ac08fc81"),
    ]:
        require(sha256((root / path).read_bytes()).hexdigest() == expected, path)
    protocol = root / "include/xrpl/protocol"
    declarations = flat(protocol / "TxSettings.h")
    enum = declarations.split("enum class Privilege : std::uint16_t {", 1)[1].split("};", 1)[0]
    for name, n in re.findall(r"(\w+)\s*=\s*(0x[0-9A-Fa-f]+)", enum):
        names[name] = int(n, 0)
    require(sorted(names.values()) == [0] + [1 << j for j in range(14)], "privilege bits")
    require("Privilege privileges{Privilege::NoPriv};" in declarations, "privilege default")
    macro = flat(protocol / "detail/transactions.macro")
    entries = re.findall(r"^TRANSACTION\((tt\w+),\s*(\d+),\s*\w+,\s*\(\{([^{}]*)\}\),", macro, re.M)
    require(len(entries) == macro.count("TRANSACTION(") == 86, "transaction count")
    masks = {}
    for tag, tx, settings in entries:
        tx = int(tx)
        require(tx not in masks, tag)
        value = 0
        if "privileges" in settings:
            parts = re.findall(r"\.privileges\s*=\s*([^,]+)", settings)
            require(len(parts) == 1, tag)
            for name in parts[0].split("|"):
                item = re.fullmatch(r"Privilege::(\w+)", name.strip())
                require(item is not None, tag)
                value |= names[item.group(1)]
        masks[tx] = value
    return sorted(masks.items())


def table(entries):
    rows = [f"({tx},0x{mask:04x})" for tx, mask in entries]
    body = ",\n   ".join(", ".join(rows[i:i+6]) for i in range(0, len(rows), 6))
    return "def masks : List (Nat × BitVec 16) :=\n  [" + body + "]"


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: mpt_sources.py PATH_TO_RIPPLED PATH_TO_PRIVILEGE_MASKS_LEAN")
    source = Path(sys.argv[2]).read_text()
    require(table(extract(Path(sys.argv[1]))) in source, "privilege table")
    print("Checked MPTInvariant source and header hashes, and 86 transaction privilege masks.")
