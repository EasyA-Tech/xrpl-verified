"""Compare the public rippled 3.5.0 DID handlers with Lean on synthetic views."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

PINS = {
    "set": ("src/libxrpl/tx/transactors/did/DIDSet.cpp", "6c40c82d2425533cccd8c95f2047ab91e2f6bd042100938d62f435dfc2138253"),
    "delete": ("src/libxrpl/tx/transactors/did/DIDDelete.cpp", "b1885c7e22a5ac6ef8104e0257db60a242b2567046d8259bcdfabf248fd80cb1"),
    "account": ("src/libxrpl/ledger/helpers/AccountRootHelpers.cpp", "ef89398aceb734e9759b32785d772732f2c6423f8981b574b83a277281569857"),
    "adjustment": ("include/xrpl/ledger/helpers/AccountRootHelpers.h", "ea5098edb5a8370e76dae898820272f5d10d84765192f3bd040fb56dfc77eecb"),
    "sponsor": ("src/libxrpl/ledger/helpers/SponsorHelpers.cpp", "21cbdd7334d31a12d6b2e88a7d077b18c1a38e03b10e9a5f67aa7143d8492d74"),
    "directory": ("src/libxrpl/ledger/ApplyView.cpp", "033a39858b19025e73564d18ed6ed49361238f216686edc847bc966159316b56"),
    "view": ("include/xrpl/ledger/ApplyView.h", "5456e01fe365c5c11a2f94bf13ec0152a1c66dffadaf298c6169df61702495c2"),
    "counts": ("include/xrpl/ledger/OwnerCounts.h", "adde131eff8baddb5eaaa569202ad0cdfff189734bd2fb7fb2bb8829b064cf2f"),
    "fees": ("include/xrpl/protocol/Fees.h", "d3af630fd78776569a02492ae2655859ccf41415cb2b8739c8c7569b6fdf617b"),
    "ter": ("include/xrpl/protocol/TER.h", "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "protocol": ("include/xrpl/protocol/Protocol.h", "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
}


def extract(base):
    files = {}
    for name, (path, expected) in PINS.items():
        data = (base / path).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"Unrecognized source {path}")
        files[name] = data.decode().splitlines(keepends=True)

    def cut(name, start, end):
        return "".join(files[name][start-1:end])

    parts = {
        "ter": cut("ter", 22, 383),
        "limits": cut("protocol", 61, 68) + cut("protocol", 254, 264),
        "fee": cut("fees", 105, 109),
        "adjustment": cut("adjustment", 49, 53),
        "counts": cut("counts", 14, 31),
        "insert": cut("view", 392, 399),
        "directory": cut("directory", 27, 188) + cut("directory", 255, 393),
        "sponsor": cut("sponsor", 141, 167),
        "accounts": (cut("account", 46, 266) + cut("account", 311, 326)
                     + cut("account", 341, 377) + cut("account", 400, 414)),
        "set": cut("set", 40, 164),
        "delete": cut("delete", 21, 77),
    }
    cpp = Path(__file__).with_name("did.cpp.in").read_text()
    for name, part in parts.items():
        tag = f"@{name}@"
        if cpp.count(tag) != 1:
            raise ValueError(f"Missing or duplicate {tag}")
        cpp = cpp.replace(tag, part)
    return cpp


def matrix(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != "af5a2b526cbf7dcc0ae0a498b3af30fb06bdfdbd4f448af6c0009015da0da442":
        raise ValueError("Expected the DIDFixture transcript")
    inputs, replies = zip(*(s.split("|") for s in data.decode("ascii").splitlines()))
    expected = dict(C=432, U=4096, R=192, I=84, M=4, D=73)
    if Counter(x[0] for x in inputs) != expected or len(set(inputs)) != len(inputs):
        raise ValueError("DID case counts or uniqueness")
    return inputs, replies


def lines(strings):
    return "".join(s + "\n" for s in strings).encode("ascii")


def run(tmp, stem, cpp, level, inputs):
    source, program = tmp / (stem+".cpp"), tmp / stem
    source.write_text(cpp)
    subprocess.run(["c++", "-std=c++23", level, source, "-o", program], check=True)
    raw = subprocess.run([program.resolve()], input=lines(inputs), stdout=subprocess.PIPE,
                         check=True).stdout
    values = raw.decode("ascii").splitlines()
    if len(values) != len(inputs) or lines(values) != raw:
        raise ValueError("Malformed results")
    return values


def main(base, tmp, path):
    tmp.mkdir(exist_ok=True, parents=True)
    cpp = extract(base)
    inputs, replies = matrix(path)
    for level in ["-O0", "-O2"]:
        values = run(tmp, "did" + level, cpp, level, inputs)
        if lines(values) != lines(replies):
            diffs = [(i, x, a, b) for i, (x, a, b) in
                     enumerate(zip(inputs, values, replies), 1) if a != b]
            raise ValueError(f"DID {level} divergence {len(diffs)}: {diffs[:3]}")
    controls = [
        ("reserve", "if (balance < reserve)", "if (balance <= reserve)", 516,
         "13869e4f7f8932889a79d1a2690295aae7bc4527b4404a6c735891312bdd0f68"),
        ("length", "field->length() > length", "field->length() >= length", 2490,
         "d427f1d0c0b78e076a1e02fa342c2b1c213b74df5934159c9c601ca3ae049e2d"),
    ]
    for label, old, new, count, digest in controls:
        if cpp.count(old) != 1:
            raise ValueError(f"Ambiguous control {label}")
        changed = run(tmp, "did-" + label, cpp.replace(old, new), "-O2", inputs)
        diffs = [f"{i} {a}" for i, (a, b) in enumerate(zip(changed, replies), 1) if a != b]
        if len(diffs) != count or sha256(lines(diffs)).hexdigest() != digest:
            raise ValueError(f"Unexpected {label} control results")
    print(f"DID native {len(inputs)} distinct cases, -O0 and -O2 exact matches, "
          "pinned control differences reserve=516 length=2490")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
