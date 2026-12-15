"""Compare unchanged rippled 3.5.0 preflight slices to FlightFixture.lean."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


# The pins cover entire files, not just selected bodies.
PINS = {
    "tx": ("src/libxrpl/tx/Transactor.cpp", "be4ee443d576784dc402a04a8a4b9962f3fcc807df5796e3615eb47200b69396"),
    "header": ("include/xrpl/tx/Transactor.h", "ccbde4e03ace2c156cae508d9b3fb86960b30d954552c5f3253d8caeceb6990e"),
    "sttx": ("src/libxrpl/protocol/STTx.cpp", "08a3ef2d0bfd12bd4a507cbf4691f43766cf194ccc8e1e18002bb35b10feecaa"),
    "object": ("src/libxrpl/protocol/STObject.cpp", "c876d64c611d3a5f1cecc743dec6323f02e365443d57d332788f247628416b2f"),
    "allow": ("src/libxrpl/ledger/helpers/SponsorHelpers.cpp", "21cbdd7334d31a12d6b2e88a7d077b18c1a38e03b10e9a5f67aa7143d8492d74"),
    "sponsor": ("include/xrpl/ledger/helpers/SponsorHelpers.h", "2cc9953456fcb31183e67d7e1cf81d25e7452d673aabc0051e11ba8e201af3b4"),
    "params": ("include/xrpl/protocol/SystemParameters.h", "d848c11aa78f3cd68e80a733146edcd5d74f04d29d603a8a0e49fdf5540e54cc"),
    "ter": ("include/xrpl/protocol/TER.h", "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "flags": ("include/xrpl/protocol/TxFlags.h", "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "macro": ("include/xrpl/protocol/detail/transactions.macro", "e20a6706c79a7e310cc07e8ea8e17b78ed06f6ca8cb6e2f17894d36566ec557b"),
    "proxy": ("include/xrpl/protocol/SeqProxy.h", "54f1314f7509a683543593df4651d39ceb7cec3bfb2f8a9fac03f80fa48ecd04"),
    "key": ("src/libxrpl/protocol/PublicKey.cpp", "547ae50757bb7699bfaaf10bda24d6f646d27bbe7ac763e1a8bb1bd85e6a06d5"),
    "xrp": ("include/xrpl/protocol/XRPAmount.h", "d63a0be2583b45edeade3e3bbe711dac4b8e580a0c8e662c92a35260e5552f4f"),
    "apply": ("include/xrpl/ledger/ApplyView.h", "5456e01fe365c5c11a2f94bf13ec0152a1c66dffadaf298c6169df61702495c2"),
    "protocol": ("include/xrpl/protocol/Protocol.h", "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
    "stamount": ("include/xrpl/protocol/STAmount.h", "2547d0a51cec07ece5b3f8a43e916677b8d7f31d3a8c94c7c8d90184ea4f880f"),
    "amount": ("src/libxrpl/protocol/STAmount.cpp", "cacae816b92a36f51c63f80a5ccded482bd2538a50c1d39f6e47b98ba3a814b6"),
}
CASES_SHA = "7d84bcec7557f82a4fd79781030a5629ebbc1b7a6348c19b4a1138dc203aa4fd"
GROUPS = dict(N=11000, T=172, F=1024, P=768, K=1512, S=756, R=258, H=2688,
              D=24, E=16, Q=24, A=1024, B=32, U=1216, V=1152, I=192)


def extract(src):
    text = {}
    for name, (path, digest) in PINS.items():
        raw = (src / path).read_bytes()
        if sha256(raw).hexdigest() != digest:
            raise ValueError(f"Expected pinned rippled 3.5.0 source for {path}")
        text[name] = raw.decode().splitlines(keepends=True)

    def cut(name, first, last):
        if not 1 <= first <= last <= len(text[name]):
            raise ValueError(name)
        return "".join(text[name][first-1:last])

    pieces = {
        "ter": cut("ter", 22, 136) + cut("ter", 243, 254) + cut("ter", 685, 690),
        "flags": cut("flags", 40, 46) + cut("flags", 471, 473),
        "apply": cut("apply", 28, 55),
        "constants": cut("protocol", 300, 300) + cut("protocol", 591, 596),
        "transaction_macros": "".join(text["macro"]),
        "proxy": cut("proxy", 36, 95),
        "xrp": cut("xrp", 247, 247) + cut("params", 31, 32) + cut("params", 38, 42),
        "keytype": cut("key", 243, 256),
        "maxnative": cut("stamount", 72, 72),
        "legal": cut("stamount", 615, 626),
        "isflag": cut("object", 508, 512),
        "sttx": cut("sttx", 203, 218) + cut("sttx", 943, 954),
        "reserve": cut("sponsor", 40, 45),
        "allowlist": cut("allow", 29, 64),
        "amount": cut("amount", 1110, 1170),
        "keydecl": cut("header", 678, 683),
        "transactor": cut("tx", 66, 409),
        "defaults": cut("tx", 429, 439),
        "invoke": cut("header", 699, 726),
    }
    cpp = Path(__file__).with_name("flight.cpp.in").read_text()
    for name, piece in pieces.items():
        tag = f"@{name}@"
        if cpp.count(tag) != 1:
            raise ValueError(f"Expected a single {tag}")
        cpp = cpp.replace(tag, piece)
    kinds = re.findall(r"^TRANSACTION\(\w+,\s*(\d+),", pieces["transaction_macros"], re.M)
    if len(kinds) != 86 or len(set(kinds)) != 86:
        raise ValueError("Unexpected transaction catalog")
    return cpp, set(kinds)


def transcript(path, kinds):
    data = path.read_bytes()
    if sha256(data).hexdigest() != CASES_SHA:
        raise ValueError("Expected the pinned Lean preflight transcript")
    pairs = [row.rsplit(" ", 1) for row in data.decode("ascii").splitlines()]
    inputs, expected = zip(*pairs)
    if Counter(line[0] for line in inputs) != GROUPS or len(set(inputs)) != len(inputs):
        raise ValueError("Incomplete or duplicated input matrix")
    for group, per_type in (("R", 3), ("T", 2)):
        counts = Counter(row.split()[1] for row in inputs if row[0] == group)
        if counts != {k: per_type for k in kinds}:
            raise ValueError(f"Incomplete {group} transaction catalog")
    return inputs, expected


def lines(items):
    return "".join(line + "\n" for line in items).encode("ascii")


def run(tmp, stem, cpp, inputs, level):
    file = tmp / f"{stem}.cpp"
    binary = tmp / stem
    file.write_text(cpp)
    subprocess.run(["c++", "-std=c++23", level, "-o", binary, file], check=True)
    raw = subprocess.run([binary.resolve()], input=lines(inputs), stdout=subprocess.PIPE,
                         check=True).stdout
    output = raw.decode("ascii").splitlines()
    if len(output) != len(inputs) or lines(output) != raw or any(
            not re.fullmatch(r"-?\d+", x) for x in output):
        raise ValueError(f"Malformed {stem} results")
    return output


def main(src, tmp, evidence):
    tmp.mkdir(exist_ok=True, parents=True)
    cpp, kinds = extract(src)
    inputs, expected = transcript(evidence, kinds)
    for level in ("-O0", "-O2"):
        observed = run(tmp, "flight" + level, cpp, inputs, level)
        if lines(observed) != lines(expected):
            mismatch = [(i, x, a, e) for i, (x, a, e) in
                        enumerate(zip(inputs, observed, expected), 1) if a != e]
            raise ValueError(f"{level} native divergence {len(mismatch)} rows, "
                             f"first (line, input, native, Lean) {mismatch[:4]}")
    controls = [
        ("network", "nodeNID <= 1024", "nodeNID < 1024", 2074,
         "79380977caf548dfda38e6241c043dfdc054f35b29f6b147a230857ec90711bd"),
        ("depth", "if (depth > 10)", "if (depth >= 10)", 27,
         "a31ea0811ef66f0c5209d812afacf0b62c36c4239f3c116016fabad300989912"),
        ("reserve", "if (!isReserveSponsorAllowed(ctx.tx.getTxnType()))", "if (false)", 248,
         "d43cb33649e2d7950fa98e1f6f9a45d6fe886bec08b7afdaefbda7d44bb9d435"),
    ]
    summary = []
    for name, old, new, count, digest in controls:
        if cpp.count(old) != 1:
            raise ValueError(f"Ambiguous mutation {name}")
        observed = run(tmp, "flight-control-" + name, cpp.replace(old, new), inputs, "-O2")
        changed = [f"{j} {a}" for j, (a, b) in enumerate(zip(observed, expected), 1) if a != b]
        if len(changed) != count or sha256(lines(changed)).hexdigest() != digest:
            raise ValueError(f"Unexpected {name} control, {len(changed)} differences")
        summary.append(f"{name}={len(changed)}")
    print(f"preflight native {len(inputs)} distinct cases, -O0 and -O2 exact matches, "
          f"pinned control differences {', '.join(summary)}")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))

