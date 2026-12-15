"""Compare the pinned ValidLoanBroker methods with the executable Lean model.

Requires Python 3.10+, a C++20 compiler and Lean 4.19.0.
Only temporary build products are written. See ../InvariantBroker.md.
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
METHODS = "src/libxrpl/tx/invariants/LoanBrokerInvariant.cpp"
SOURCE_SHA256 = "8e384dfc900988f2f68dc0f7534bb539ca056c0df110592287175fa8ce356dfe"
EXPECTED = {
    "cases": 7970,
    "passed": 4353,
    "rejected": 3617,
    "control_disagreements": 2983,
    "cases_sha256": "e70d921c8a160165028ffc108ed85e49c614a3f7f4c130065b6c8ce6a05d7991",
    "verdict_sha256": "17ca948bd9225ef25571e6752e5ab92ff62081d74ed39f7358812c3a0862fc48",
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
        raise SystemExit("LoanBrokerInvariant.cpp does not match the pinned 3.5.0 release")
    # Full original visitEntry, goodZeroDirectory and finalize method bodies, with enclosing
    # namespace and lightweight types supplied by the adapter.
    methods = "\n".join(raw.decode().splitlines()[26:310])
    adapter = (HERE / "broker.cpp.in").read_text(encoding="utf-8")
    if adapter.count("@@METHODS@@") != 1:
        raise SystemExit("Adapter insertion point missing or duplicated")
    return adapter.replace("@@METHODS@@", methods)


def cases():
    """Generate all fixture families, de-duplicate and sort before comparison."""
    samples = set()

    def put(mode, tx=75, rc=0, action=0, live=7, links=3, asset=0, edits=None):
        # Mode, type, TER, callback profile, broker/new-vault/old-vault presence,
        # endpoint bits, asset profile, directory, prior/new LoanSequence,
        # prior/new OwnerCount, prior/final debt, cover, balance, flags,
        # optional domain (-1 absent), prior vault scale profile.
        row = [mode, tx, rc, action, live, links, asset, 0, 5, 5, 0, 0, 0, 7, 5, 5, 0, -1, 0]
        for index, value in (edits or {}).items():
            row[index] = value
        if len(row) != 19 or (asset == 3 and row[15] < 0):
            raise ValueError("Incorrect fixture")
        samples.add(tuple(row))

    for head in itertools.product([0, 1, 7], [0, 75], [0, 147], range(19), range(8)):
        put(*head)
    for mode, action, live, links in itertools.product(
        [0, 7], [5, 6, 7, 8, 16], [0, 3], range(16)
    ):
        put(mode, action=action, live=live, links=links)
        put(mode, action=action, live=live, links=links, edits={13: -1})

    high = 2**32 - 1
    for mode, tx, action in itertools.product([0, 2, 7], [0, 75], [0, 1, 2, 4, 11, 18]):
        for flags, domain in itertools.product([0, 65536, 2, 65537, high], [-1, 0, 12]):
            put(mode, tx, action=action, edits={16: flags, 17: domain})
        for root, owners in itertools.product(range(10), [0, 1]):
            put(mode, tx, action=action, edits={7: root, 11: owners})
        for index, value in itertools.product([8, 9, 10, 11], [0, 1, 5, 6, high]):
            put(mode, tx, action=action, edits={index: value})
        for index, value in itertools.product([13, 14], [-1, 0, 4, 5, 6]):
            put(mode, tx, action=action, edits={index: value})

    for mode, tx, live, asset, scale, debt in itertools.product(
        [0, 1], [0, 75], [3, 7], [0, 1, 3], range(5),
        [-101, -100, -99, -10, -9, -1, 0, 1, 9, 10, 99, 100, 101]
    ):
        put(mode, tx, action=2, live=live, asset=asset, edits={12: debt, 18: scale})

    for mode, tx, asset, cover, balance in itertools.product(
        [0, 4, 8, 12], [0, 75], range(4), [-1, 0, 1, 4, 5, 6], [-5, -1, 0, 1, 4, 5, 6]
    ):
        if asset == 3 and balance < 0:
            continue
        for links in ([0, 1, 3] if asset == 0 else [3]):
            put(mode, tx, action=0, asset=asset, links=links, edits={14: cover, 15: balance})
    return sorted(samples)



def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from InvariantBroker."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    collect("InvariantBroker")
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

    original = native("broker", source)
    formal = subprocess.check_output(
        [args.lean, "--trust=0", "-DwarningAsError=true", "--run",
         str(HERE / "BrokerFixture.lean"), str(inputs)], env=env,
    ).decode("ascii").splitlines()
    if len(original) != len(rows) or len(formal) != len(rows):
        raise SystemExit("A runner returned an incorrect number of results")
    for row, a, b in zip(rows, original, formal):
        if a != b or a not in {"0", "1"}:
            raise SystemExit(f"Different verdicts for {row}, C++ {a!r}, Lean {b!r}")

    # One deliberately changed comparison in a separate temporary binary.
    marker = "before->at(sfLoanSequence) >"
    if source.count(marker) != 1:
        raise SystemExit("Missing or ambiguous control site")
    control = native("control", source.replace(marker, marker + "="))
    if len(control) != len(rows) or set(control) != {"0", "1"}:
        raise SystemExit("Unexpected control output")
    changed = [row for row, a, b in zip(rows, original, control) if a != b]
    # Action 18 also has a second broker whose prior and terminal sequence
    # numbers both equal field 9. All other direct writes use fields 8 and 9.
    if not changed or any(row[8] != row[9] and row[3] != 18 for row in changed):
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
    with tempfile.TemporaryDirectory(prefix="xrpl-broker-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()
