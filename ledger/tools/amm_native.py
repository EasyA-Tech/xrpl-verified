"""Differential check of ValidAMM on typed synthetic callbacks."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

PINS = {
    "number_h": ("include/xrpl/basics/Number.h", "75313cc14dd41c346b04ea0c40bfe0c7c310b2d03ba661c467e726215027176d"),
    "source": ("src/libxrpl/tx/invariants/AMMInvariant.cpp", "446067acf7cf849f50632214d55f3254ebab9247e490afab91824dacbd5177a5"),
    "header": ("include/xrpl/tx/invariants/AMMInvariant.h", "a3ce8892751d64f166db521822006fd09b3650bf71b626548ad353e7937aef42"),
    "helper": ("src/libxrpl/ledger/helpers/AMMHelpers.cpp", "ead2e3a2315e8347701bd2bfcf5c01760507fadf84bb4a4d88c39af088889c1d"),
    "distance": ("include/xrpl/ledger/helpers/AMMHelpers.h", "b485fbfce027f5864816cfc052f76e7e08e6b448149a818ce808ffc6a3c52a94"),
    "core": ("include/xrpl/protocol/AMMCore.h", "6b1295e1418ee2279fc153de39d8fdeee0dac70a44472fe3e701ee1d23f21f70"),
    "entries": ("include/xrpl/protocol/detail/ledger_entries.macro", "2ad6205522d240784dd486d8a0147a396df91d079e660b98a07b0a7e3950e5c8"),
    "transactions": ("include/xrpl/protocol/detail/transactions.macro", "e20a6706c79a7e310cc07e8ea8e17b78ed06f6ca8cb6e2f17894d36566ec557b"),
    "flags": ("include/xrpl/protocol/LedgerFormats.h", "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "codes": ("include/xrpl/protocol/TER.h", "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "number": ("src/libxrpl/basics/Number.cpp", "f7c4a9174da5a036008293c8587cbdea9ab9f87a1b22aa7ba013e34c0ce26f38"),
    "rules": ("src/libxrpl/protocol/Rules.cpp", "53d447666d9ed2126ccfeb862ce47052ba524ea5e244f8bd334f0dd647eb2546"),
    "tokens": ("src/libxrpl/ledger/helpers/TokenHelpers.cpp", "e80d315297b791a2374b110beeea5c8b1b6ed6e767f67388793ad4bbf963f913"),
    "xrp": ("src/libxrpl/ledger/helpers/AccountRootHelpers.cpp", "ef89398aceb734e9759b32785d772732f2c6423f8981b574b83a277281569857"),
    "fields": ("include/xrpl/protocol/detail/sfields.macro", "c7567717e4391d7d937110f927a4444649953e9cd3bccf7f4cebd3348fe41953"),
}

def extract(base):
    files = {}
    for name, (path, digest) in PINS.items():
        data = (base / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Source mismatch for {name}")
        files[name] = data.decode("utf-8")

    def cut(name, first, last):
        return "".join(files[name].splitlines(keepends=True)[first-1:last])

    def one(name, pattern):
        matches = re.findall(pattern, files[name])
        if len(matches) != 1:
            raise ValueError(f"Expected one match in {name} for {pattern}")
        return matches[0]

    constants = []
    for file, macro, names in [
        ("entries", "LEDGER_ENTRY", "ltAMM ltACCOUNT_ROOT ltRIPPLE_STATE ltMPTOKEN"),
        ("flags", "LSF_FLAG", "lsfAMMNode lsfMPTAMM"),
        ("transactions", "TRANSACTION", "ttPAYMENT ttOFFER_CREATE ttCHECK_CASH ttAMM_CLAWBACK "
         "ttAMM_CREATE ttAMM_DEPOSIT ttAMM_WITHDRAW ttAMM_VOTE ttAMM_BID ttAMM_DELETE"),
    ]:
        for name in names.split():
            value = one(file, rf"{macro}\({name},\s*(0x[0-9a-fA-F]+|\d+)")
            constants.append(f"constexpr int {name} = {value};")
    for name in ["tesSUCCESS", "tecINCOMPLETE", "tecAMM_FAILED", "tecPRECISION_LOSS"]:
        constants.append(f"constexpr int {name} = " + one("codes", rf"\b{name}\s*=\s*(\d+)") + ";")
    constants.append(one("core", r"constexpr std::uint32_t kLPTokenFloorDivisor = [\d']+;"))
    constants.append(one("distance", r"inline Number const kAMMInvariantRelativeTolerance\{1, -11\};"))
    for name, expected in [("sfAMMID", ("UINT256", "14")), ("sfAccount", ("ACCOUNT", "1")),
                           ("sfFlags", ("UINT32", "2")), ("sfLPTokenBalance", ("AMOUNT", "31"))]:
        if one("fields", rf"TYPED_SFIELD\({name},\s*(\w+),\s*(\d+)") != expected:
            raise ValueError(f"Field mismatch for {name}")
    cpp = Path(__file__).with_name("amm.cpp.in").read_text()
    for key, replacement in {
        "number": "\n".join(line for name in ["number_h", "number"]
                       for line in files[name].splitlines()
                       if not line.startswith(("#pragma once", "#include <xrpl/"))),
        "constants": "\n".join(constants),
        "declaration": cut("header", 16, 59),
        "distance": cut("distance", 152, 164),
        "helpers": cut("helper", 45, 54) + cut("helper", 390, 420) + cut("helper", 444, 467),
        "invariant": cut("source", 26, 406),
    }.items():
        key = f"@{key}@"
        if cpp.count(key) != 1:
            raise ValueError(f"Invalid insertion marker {key}")
        cpp = cpp.replace(key, replacement)
    return cpp


def run(folder, name, source, level, cases):
    path = folder / (name + ".cpp")
    program = (folder / name).resolve()
    path.write_text(source)
    subprocess.run(["c++", "-std=c++23", level, path, "-o", program], check=True)
    output = subprocess.run([program], input=cases, stdout=subprocess.PIPE, check=True).stdout
    verdicts = output.splitlines()
    if len(verdicts) != 22176 or set(verdicts) != {b"0", b"1"}:
        raise ValueError("Invalid verdict stream")
    return verdicts


def main(base, scratch, transcript):
    source = extract(base)
    data = transcript.read_bytes()
    digest = "3cfcc8e370b344964f1fdd2de08301596149e0a011d4bbbaff57a9f681edbe11"
    if sha256(data).hexdigest() != digest:
        raise ValueError("Unexpected AMMFixture transcript")
    inputs, replies = zip(*(row.split(b"|") for row in data.splitlines()))
    if len(inputs) != 22176 or len(set(inputs)) != len(inputs):
        raise ValueError("Unexpected test count or repeated input")
    scratch.mkdir(exist_ok=True, parents=True)
    cases = b"\n".join(inputs) + b"\n"

    def compare(label, cpp, level):
        outputs = run(scratch, f"amm-{label}", cpp, level, cases)
        return [i for i, (a, b) in enumerate(zip(outputs, replies)) if a != b]

    for level in ["-O0", "-O2"]:
        diffs = compare(level, source, level)
        if diffs:
            excerpt = [(i, inputs[i], replies[i]) for i in diffs[:4]]
            raise ValueError(f"{level} differed on {len(diffs)} rows including {excerpt}")
    controls = {
        "round": (16, "617682a1e5c24b6aab49df7e40af84b9e8d99d1dd1ee0be27ab1817f6095c96c"),
        "floor": (48, "73dde49b3d1876647efc48c55ede0d87b1412dec08d9542e21016f48851b8c78"),
        "delete": (2632, "9d7ecdc41cc904630ad6687a0cd7155231418e3e93d16f29f49e05a1328a3aa8"),
        "precision": (24, "478b52d927c762058154254b5631f8bc77e6c474fae46f5c752ed78464c38444"),
        "flag": (32, "6cb8237b2c066711a45fafaa0b5f77813b9576359b536c2caf91e03b6e7fac1d"),
    }
    for name, find, change in [
        ("round", "isFeatureEnabled(fixAMMv1_3)", "false"),
        ("floor", "amount * amount2 > floorScaled", "amount * amount2 >= floorScaled"),
        ("delete", "result != tecINCOMPLETE", "true"),
        ("precision", "return ((max - min) / max) < dist", "return false"),
        ("flag", "after->isFlag(lsfMPTAMM)", "false"),
    ]:
        if source.count(find) != 1:
            raise ValueError(f"Unrecognized control {name}")
        diffs = compare(name, source.replace(find, change), "-O2")
        if (len(diffs), sha256(str(diffs).encode()).hexdigest()) != controls[name]:
            raise ValueError(f"Unexpected control result for {name}")

    print(f"ValidAMM native {len(inputs)} cases, -O0 and -O2 exact verdict matches, "
          "pinned controls round=16 floor=48 delete=2632 precision=24 flag=32")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
