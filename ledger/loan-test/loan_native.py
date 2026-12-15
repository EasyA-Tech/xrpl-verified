"""Compare the pinned ValidLoan methods with the executable Lean model.

Requires Python 3.10+, a C++20 compiler and a compiled Lean 4.19.0 package.
Only temporary build products are written. See ../LoanInvariant.md.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import re
import shutil
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
METHODS = "src/libxrpl/tx/invariants/LoanInvariant.cpp"
SOURCE_SHA256 = "130513374f33d134f77aa02defcfb62af9534c3b78118b4842abc9807a544afd"
EXPECTED = {
    "cases": 10860,
    "passed": 5946,
    "rejected": 4914,
    "control_disagreements": 557,
    "cases_sha256": "11635a0bddfbc9f592c6abbeb5c641155bf8aecae60f85d4e600b50e0a7ad954",
    "verdict_sha256": "219a981f037715815fd87deee522ab8cfc2186689d679a8ab50f4f6102a23487",
}


def pinned_code(args):
    if args.release is not None:
        raw = (args.release / METHODS).read_bytes()
    else:
        with tarfile.open(args.archive, mode="r:gz") as archive:
            member = archive.getmember(METHODS)
            if not member.isfile():
                raise SystemExit("Expected a regular source file")
            raw = archive.extractfile(member).read()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise SystemExit("LoanInvariant.cpp does not match the pinned 3.5.0 release")
    # Full original visitEntry and finalize method bodies, with enclosing
    # namespace and lightweight types supplied by the adapter.
    methods = "\n".join(raw.decode().splitlines()[25:297])
    adapter = (HERE / "loan.cpp.in").read_text(encoding="utf-8")
    if adapter.count("@@METHODS@@") != 1:
        raise SystemExit("Adapter insertion point missing or duplicated")
    return adapter.replace("@@METHODS@@", methods)


def cases():
    samples = set()

    def put(*head, edits=None):
        # Mode, transaction, result, callback action, before and after flags,
        # lookup case, asset. Follow with redemption, start, interval, old/new
        # remaining, old/new due dates, old/new totals, old/new principal,
        # management fee, periodic payment and the three fee observations.
        row = [*head, 170, 100, 5, 3, 2, 110, 115, 120, 100, 100, 80, 5, 2, 0, 0, 0]
        for index, value in (edits or {}).items():
            row[index] = value
        if len(row) != 24:
            raise ValueError("Incorrect fixture width")
        samples.add(tuple(row))

    for head in itertools.product(
        [0, 1], [0, 80, 81, 82, 84], [0, 147], range(4), [0], [0], range(4), range(3)
    ):
        put(*head)

    high = 2**32 - 1
    alternatives = {
        8: [169, 171, high], 9: [0, high], 10: [0, 1, high],
        11: [0, 1, 2], 12: [0, 3, high], 13: [0, 110, 111, 116],
        14: [0, 110, 114, 120, 121], 16: [-1, 0, 83, 84, 85, 121],
        18: [-1, 0, 100, 101], 19: [-1, 0, 21, 22], 20: [-1, 0, 1],
        21: [-1], 22: [-1], 23: [-1],
    }
    for head in itertools.product(
        [0, 1], [0, 80, 81, 82, 84], [0, 147], range(3), [0], [0], [3], range(3)
    ):
        for flag in (1 << 16, 1 << 17, 1 << 18):
            for index in (4, 5):
                put(*head, edits={index: flag})
        for index, values in alternatives.items():
            for value in values:
                put(*head, edits={index: value})
        for remaining, due in itertools.product([0, 1], [0, 20]):
            put(*head, edits={12: remaining, 14: due, 16: 0, 18: 0, 19: 0})
        put(*head, edits={16: 120, 18: 100})
        put(*head, edits={9: high, 10: high, 12: high, 8: high})
        put(*head, edits={16: 120, 18: 99})
    return sorted(samples)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from InvariantLoan."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    collect("InvariantLoan")
    output = tmp / "olean"
    output.mkdir()
    env = dict(os.environ, TMPDIR=str(tmp), LEAN_PATH=str(output))
    def compile_one(name):
        result = subprocess.run(
            [lean, "--trust=0", "-DwarningAsError=true", "-o",
             str(output / (name + ".olean")), name + ".lean"],
            cwd=proofs, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        if result.returncode:
            raise SystemExit(f"Build failed for {name}: {result.stdout}")
    pending = set(deps)
    with ThreadPoolExecutor(max_workers=2) as pool:
        while pending:
            ready = sorted(name for name in pending if not (deps[name] & pending))
            if not ready:
                raise SystemExit("Cyclic module imports")
            list(pool.map(compile_one, ready))
            pending.difference_update(ready)
    return str(output)


def run(args, tmp):
    rows = cases()
    text = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    payload = text.encode("ascii")
    source = pinned_code(args)
    inputs = tmp / "cases.txt"
    inputs.write_bytes(payload)
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Expected Lean 4.19.0")
    path = args.lean_path or build_model(args.lean, args.proof_dir.resolve(), tmp)
    env = dict(os.environ, TMPDIR=str(tmp), LEAN_PATH=path)

    def native(name, body):
        cpp = tmp / (name + ".cpp")
        binary = tmp / name
        cpp.write_text(body, encoding="utf-8")
        subprocess.run(
            [args.cxx, "-std=c++20", "-O2", str(cpp), "-o", str(binary)],
            env=env, check=True,
        )
        return subprocess.check_output(
            [str(binary)], env=env, input=payload
        ).decode("ascii").splitlines()

    original = native("loan", source)
    formal = subprocess.check_output(
        [args.lean, "--trust=0", "-DwarningAsError=true", "--run",
         str(HERE / "LoanFixture.lean"), str(inputs)], env=env,
    ).decode("ascii").splitlines()
    if len(original) != len(rows) or len(formal) != len(rows):
        raise SystemExit("A runner returned an incorrect number of results")
    for row, a, b in zip(rows, original, formal):
        if a != b or a not in {"0", "1"}:
            raise SystemExit(f"Different verdicts for {row}, C++ {a!r}, Lean {b!r}")

    # One deliberately changed comparison in a separate temporary binary.
    marker = "kLoanRedemptionBuffer >"
    if source.count(marker) != 1:
        raise SystemExit("Missing or ambiguous control site")
    control = native("control", source.replace(marker, marker + "="))
    if len(control) != len(rows) or set(control) != {"0", "1"}:
        raise SystemExit("Unexpected control output")
    changed = [row for row, a, b in zip(rows, original, control) if a != b]
    if not changed or any(row[8] != row[9] + row[10]*row[12] + 60 for row in changed):
        raise SystemExit("Unexpected boundary-control disagreements")

    summary = {
        "cases": len(rows),
        "passed": original.count("1"),
        "rejected": original.count("0"),
        "control_disagreements": len(changed),
        "cases_sha256": hashlib.sha256(payload).hexdigest(),
        "verdict_sha256": hashlib.sha256("".join(formal).encode("ascii")).hexdigest(),
    }
    if summary != EXPECTED:
        raise SystemExit(f"Results differ from pinned expectations: {summary}")
    print(json.dumps(summary, indent=2, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    model = parser.add_mutually_exclusive_group()
    model.add_argument("--lean-path", help="Use a precompiled Lean module search path")
    model.add_argument("--proof-dir", type=Path, default=HERE.parent / "proofs",
                       help="Directory to compile imports from, defaults to the package proofs")
    parser.add_argument("--cxx", default="clang++", help="C++20 compiler executable")
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--release", type=Path, help="Pinned source checkout root")
    sources.add_argument(
        "--archive", type=Path, default=HERE.parent / "sources" / "xrpl-3.5.0.tar.gz",
        help="Pinned source archive, defaults to the package snapshot",
    )
    args = parser.parse_args()
    path = shutil.which(args.lean)
    if not path:
        raise SystemExit("Cannot find lean")
    args.lean = str(Path(path).absolute())
    with tempfile.TemporaryDirectory(prefix="xrpl-loan-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()
