"""Verify selected native XRP bridge helpers against Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler supporting unsigned __int128.
Only temporary build products are written. See ../BridgeNative.md.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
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
PINS = {
    "code": ("src/libxrpl/tx/transactors/bridge/XChainBridge.cpp",
             "97a89d7146c8ecc42dd4b237d7e3ebb98c3a34160b1a42db1cea5ec17f8049b3"),
    "math": ("src/libxrpl/protocol/STAmount.cpp",
             "cacae816b92a36f51c63f80a5ccded482bd2538a50c1d39f6e47b98ba3a814b6"),
    "ter": ("include/xrpl/protocol/TER.h",
            "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
}

def pinned_code(args):
    if args.release is not None:
        raw = {k: (args.release / path).read_bytes() for k,(path,_) in PINS.items()}
    else:
        raw = {}
        with tarfile.open(args.archive, mode="r:gz") as archive:
            for k,(path,_) in PINS.items():
                member = archive.getmember(path)
                if not member.isfile():
                    raise SystemExit("Expected a regular source file")
                raw[k] = archive.extractfile(member).read()
    for k,(name,digest) in PINS.items():
        if hashlib.sha256(raw[k]).hexdigest() != digest:
            raise SystemExit(f"Unexpected pinned source {name}")
    def cut(name, start, end):
        return "".join(raw[name].decode().splitlines(keepends=True)[start-1:end])
    parts = {"ter": cut("ter",22,383), "predicates": cut("ter",673,696),
             "divide": cut("math",1219,1285), "methods": cut("code",355,744)}
    adapter = (HERE / "bridge.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

def cases():
    samples = set()
    # D: fixed downward rounding, both settings of the quotient adjustment.
    for count in range(1,258):
        pools = {0,1,2,9,10,11,count-1,count,count+1,2*count-1,10**15-1,
                 10**15,10**15+1,10**17-1,10**17}
        den = count
        while den < 10**15:
            den *= 10
        high = (2**63-6)*den // 10**17
        pools.update(n for n in [high-1,high,high+1,high+2] if 0 <= n <= 10**17)
        for v2,pool in itertools.product([0,1],pools):
            samples.add(("D",v2,pool,count))

    # F: local door = 1. Alternative owner = 2. Destination 3 can be absent.
    # Payees 4/5/6/7 are present, absent, restricted, or require a tag.
    def case(keep=1, dst=3, owner=2, amount=10, pool=11, tag=0, bypass=0,
             present=1, directory=1, auth=0, bank=30, funds=18, state=1,
             rewards=(4,4,6), v2=1):
        samples.add(("F",v2,keep,dst,owner,amount,pool,tag,bypass,present,
                     directory,auth,bank,funds,state,len(rewards),*rewards))

    # Main payment boundaries: reserve = 7, base account creation = 10.
    for (keep,owner),dst,state,amount,tag,bypass,auth,delta in itertools.product(
            [(0,1),(1,1),(1,2)],[1,2,3],range(7),[9,10,11],[0,1],[0,1],[0,1],[-1,0,1]):
        case(keep,dst,owner,amount,tag=tag,bypass=bypass,auth=auth,bank=amount+7+delta,
             state=state,rewards=(4,5,4))

    # Rewards, partial failures, owner aliasing and optional claim removal.
    for (keep,owner,present),state,bank,funds,rewards,directory,auth in itertools.product(
            [(0,1,0),(0,1,1),(1,1,1),(1,2,1)],range(4),[16,17,20,23,27,28],
            [7,10,18],[(),(4,),(5,6,7),(4,4,4),(1,2,3),(6,4,2,7),(7,6,5,4)], [0,1],[0,1]):
        case(keep=keep,owner=owner,present=present,state=state,bank=bank,funds=funds,
             rewards=rewards,directory=directory,auth=auth)

    for pool,n,v2 in itertools.product([0,1,2,99,10**15,10**17-1,10**17],
                                       [1,2,10,100,256,257],[0,1]):
        case(pool=pool,bank=30,funds=10**17-1000,rewards=(4,)*n,v2=v2)
    return sorted(samples)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the two selected bridge modules."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    collect("BridgeFinalize")
    collect("BridgeShare")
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


EXPECTED = {
    "division_cases": 7760,
    "finalizer_cases": 12684,
    "inner_applied": 7052,
    "claim_removed": 4737,
    "final_status": {"0": 3702, "104": 4106, "143": 2088, "139": 1125, "125": 48, "-195": 1615},
    "control_disagreements": {"reserve": 2107, "apply": 4768, "quotient": 213},
    "cases_sha256": "f803bd9a43356a3da690e9e42d4660d3b8951a7a1b7eb7fd94949dc1cac07356",
    "results_sha256": "a5c9e4d27d10204a27cdf088d8c6039d4c404ae74b30eb7c27827c7cea29d321",
}


def run(args, tmp):
    rows = cases()
    payload = "".join(" ".join(map(str,row)) + "\n" for row in rows).encode("ascii")
    source = pinned_code(args)
    inputs = tmp / "cases.txt"
    inputs.write_bytes(payload)
    version = subprocess.check_output([args.lean,"--version"],text=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Expected Lean 4.19.0")
    path = args.lean_path or build_model(args.lean, args.proof_dir.resolve(), tmp)
    env = dict(os.environ,TMPDIR=str(tmp),LEAN_PATH=path)

    def native(stem, body, opt="-O2"):
        cpp = tmp / (stem + ".cpp")
        binary = tmp / stem
        cpp.write_text(body,encoding="utf-8")
        subprocess.run([args.cxx,"-std=c++23",opt,str(cpp),"-o",str(binary)],env=env,check=True)
        result = subprocess.check_output([str(binary)],env=env,input=payload)
        if len(result.splitlines()) != len(rows):
            raise SystemExit(f"{stem}: wrong result count")
        return result

    formal = subprocess.check_output(
        [args.lean,"--trust=0","-DwarningAsError=true","--run",
         str(HERE / "BridgeFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("bridge"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    status = Counter()
    applications = removals = divisions = 0
    for row,line in zip(rows,outputs):
        values = list(map(int,line.split()))
        if row[0] == "D":
            if values != [row[2]//row[3]]:
                raise SystemExit("Mismatch with integer division")
            divisions += 1
        else:
            if len(values) != 28 or values[4] != int(values[3] == 0):
                raise SystemExit("Unexpected finalizer output")
            status[str(values[3])] += 1
            applications += values[5]
            removals += values[6]

    controls = {}
    for name,old,new in [
        ("reserve","availableBalance < amt + reserve","availableBalance <= amt + reserve"),
        ("apply","!isTesSuccess(*result.mainFundsTer) || isTesSuccess(*result.rewardTer)",
         "!isTesSuccess(*result.mainFundsTer) && isTesSuccess(*result.rewardTer)"),
        ("quotient","asset, quotient + 5, offset","asset, quotient + 150, offset")]:
        if source.count(old) != 1:
            raise SystemExit(f"Ambiguous control site {name}")
        changed = native(name,source.replace(old,new)).decode("ascii").splitlines()
        controls[name] = sum(a != b for a,b in zip(changed,outputs))
        if not controls[name]:
            raise SystemExit(f"Undetected control {name}")

    summary = {
        "division_cases": divisions, "finalizer_cases": len(rows) - divisions,
        "inner_applied": applications, "claim_removed": removals,
        "final_status": dict(status), "control_disagreements": controls,
        "cases_sha256": hashlib.sha256(payload).hexdigest(),
        "results_sha256": hashlib.sha256(formal).hexdigest(),
    }
    if summary != EXPECTED:
        raise SystemExit(f"Results differ from pinned expectations: {summary}")
    print(json.dumps(summary,indent=2,sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    model = parser.add_mutually_exclusive_group()
    model.add_argument("--lean-path", help="Use a precompiled Lean module search path")
    model.add_argument("--proof-dir", type=Path, default=HERE.parent / "proofs",
                       help="Directory to compile imports from, defaults to the package proofs")
    parser.add_argument("--cxx", default="clang++", help="C++23 compiler executable")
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
    with tempfile.TemporaryDirectory(prefix="xrpl-bridge-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()
