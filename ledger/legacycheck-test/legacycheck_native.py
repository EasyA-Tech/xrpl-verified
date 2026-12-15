"""Offline legacy MPT rate arithmetic comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../LegacyCheckNative.md.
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
    "rateH": ("include/xrpl/protocol/Rate.h",
        "a88b2a59143b5335be94db93adf3d56484d7c13a319a2c0a4c2914fcb2c18371"),
    "rate": ("src/libxrpl/protocol/Rate2.cpp",
        "8afbb3a0b637cfc6e52d7cd03a15693ea5fd6b9904673d669acb31d438538af5"),
    "stCpp": ("src/libxrpl/protocol/STAmount.cpp",
        "cacae816b92a36f51c63f80a5ccded482bd2538a50c1d39f6e47b98ba3a814b6"),
    "mpt": ("include/xrpl/protocol/MPTAmount.h",
        "23438f4e1b901d8c008205b4e5d5686b6a0cb7a4fc6ba9c52b770b8170fe921e"),
    "protocol": ("include/xrpl/protocol/Protocol.h",
        "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
    "numberH": ("include/xrpl/basics/Number.h",
        "75313cc14dd41c346b04ea0c40bfe0c7c310b2d03ba661c467e726215027176d"),
    "number": ("src/libxrpl/basics/Number.cpp",
        "f7c4a9174da5a036008293c8587cbdea9ab9f87a1b22aa7ba013e34c0ce26f38"),
    "st": ("include/xrpl/protocol/STAmount.h",
        "2547d0a51cec07ece5b3f8a43e916677b8d7f31d3a8c94c7c8d90184ea4f880f"),
    "iouH": ("include/xrpl/protocol/IOUAmount.h",
        "741de0f39b3068ba6d132619723522c09701b044e5b21d933283769ab168866b"),
    "iou": ("src/libxrpl/protocol/IOUAmount.cpp",
        "2ae9b3af56136a15f3d57744fe966376d75deea1c72afc40c712f1ec5257809e"),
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
    parts={
        "numberH":cut("numberH",5,988), "number":cut("number",6,1686),
        "iouH":cut("iouH",25,186), "iou":cut("iou",22,90),
        "constants":cut("st",61,68)+cut("st",72,72), "cap":cut("protocol",300,300),
        "mpt":cut("mpt",24,42)+cut("mpt",70,73), "ctor":cut("mpt",93,95),
        "stH":cut("st",123,132)+cut("st",140,143)+cut("st",300,302), "stImpl":cut("st",382,386)+
            cut("st",541,551)+cut("st",567,583),
        "calc":cut("stCpp",54,56)+cut("stCpp",287,332)+cut("stCpp",815,870)+
            cut("stCpp",1180,1195)+cut("stCpp",1219,1322),
        "rate":cut("quality",81,81)+cut("rateH",20,41)+cut("rate",12,22)+
            cut("rate",33,42)+cut("rate",68,77),
    }
    adapter = (HERE / "legacycheck.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["small","decimal","bounds","generated"]
ONE=10**9
I64=2**63-1
U32=2**32-1


def cases():
    rows=set()
    cross=itertools.product
    rates=[ONE,ONE+1,1010000000,1125000000,1250000000,1500000000,2*ONE,
           2000000001,3*ONE,4*ONE,U32-1,U32]
    for s,r,use in cross(range(4),range(4),range(2)):
        for a,q in cross([*range(16),99,100,101,998,999,1000,1001],rates):
            rows.add((0,s,r,use,a,q))
        for n,d,q in cross([10**15,2**53,10**16,10**17,10**18],
                [-6,-5,-4,-1,0,1,4,5,6,15,55,500,501],rates):
            rows.add((1,s,r,use,n+d,q))
        # Straddle signed product and unsigned pre-division thresholds.
        for q in rates:
            for n in [I64,(I64*ONE)//q,(2**63*q)//(100*ONE),(2**64*q)//(100*ONE)]:
                for d in [-100,-5,-2,-1,0,1,2,5,100]:
                    if n+d<=I64:
                        rows.add((2,s,r,use,n+d,q))
        # Reproducible integer recurrence, independent of the Python random module.
        seed=36103
        def value(modulus):
            nonlocal seed
            seed=seed*48271%2147483647
            return seed*modulus//2147483647
        for i in range(200):
            a=value([10000,10**16,10**17,I64+1][i%4])
            q=ONE+value(U32-ONE+1)
            rows.add((3,s,r,use,a,q))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the legacy MPT rate fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["LegacyMptNumber"]:
        collect(name)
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


def observations(rows,outputs):
    groups=Counter()
    results=Counter()
    profiles={}
    divisions={}
    for row,line in zip(rows,outputs):
        g,s,r,use,a,q=row
        groups[GROUPS[g]]+=1
        group,product,quotient=map(int,line.split())
        if group!=g or not (-1<=product<=I64 and -1<=quotient<=I64):
            raise SystemExit("Wrong group or result out of range")
        profiles.setdefault((a,q),set()).add((product,quotient))
        divisions.setdefault((s,r,a,q),{})[use]=quotient
        if q==ONE:
            if product!=a or quotient!=a:
                raise SystemExit("Parity did not preserve input")
            results["parity"]+=1
        if product==-1:
            results["product_error"]+=1
        if quotient==-1:
            results["number_error" if use else "legacy_error"]+=1
        if a and product==0:
            results["rounded_product_zero"]+=1
        if a and quotient==0:
            results["rounded_quotient_zero"]+=1
    return {"cases":len(rows),"groups":dict(groups),"results":dict(results),
            "division_differences":sum(v[0]!=v[1] for v in divisions.values()),
            "different_across_profiles":sum(len(v)>1 for v in profiles.values())}


EXPECTED = {
  "cases": 52192,
  "cases_sha256": "f73c97e5f94946e7df001025da6d286718eab04eef0bf93d171170fec435e761",
  "control_disagreements": {
    "align": 17856,
    "as_amount": 48288,
    "directed": 9365,
    "division": 23440,
    "factor": 46940,
    "nearest": 10968,
    "nudge": 1092,
    "parity": 416,
    "switch": 13639,
    "tie": 1267
  },
  "different_across_profiles": 1509,
  "division_differences": 13639,
  "groups": {
    "bounds": 12000,
    "decimal": 24960,
    "generated": 6400,
    "small": 8832
  },
  "results": {
    "legacy_error": 6256,
    "parity": 3552,
    "product_error": 3926,
    "rounded_quotient_zero": 368
  },
  "results_sha256": "bf0628e89fc662305de3df4882bf3b720a483179413d36aff811611e51c4795a"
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
         str(HERE / "LegacyCheckFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("legacycheck"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("parity","if (rate == kParityRate)\n        return amount;\n\n    return multiply","if (false)\n        return amount;\n\n    return multiply"),
        ("as_amount","return {noIssue(), rate.value, -9, false};","return {noIssue(), rate.value, -10, false};"),
        ("factor","auto const r = Number{v1} * Number{v2};","auto const r = Number{v1};"),
        ("division","return STAmount{asset, Number{num} / Number{den}};","return STAmount{asset, Number{num}};"),
        ("switch","if (isFeatureEnabled(featureMPTokensV2, /*resultIfNoRules*/ true) &&","if (true &&"),
        ("nearest","NumberRoundModeGuard const rg(Number::RoundingMode::ToNearest);","NumberRoundModeGuard const rg(Number::RoundingMode::TowardsZero);"),
        ("nudge","quotient + 5, offset","quotient, offset"),
        ("align","numOffset - denOffset - 17;","numOffset - denOffset - 16;"),
        ("tie","return Round::Even;","return Round::Up;"),
        ("directed","if (mode == RoundingMode::TowardsZero)","if (mode == RoundingMode::TowardsZero || mode == RoundingMode::Upward)")]:
        if source.count(old) != 1:
            raise SystemExit(f"Ambiguous control site {name}")
        changed = native(name,source.replace(old,new)).decode("ascii").splitlines()
        controls[name] = sum(a != b for a,b in zip(changed,outputs))
        if not controls[name]:
            raise SystemExit(f"Undetected control {name}")

    summary.update({
        "control_disagreements": controls,
        "cases_sha256": hashlib.sha256(payload).hexdigest(),
        "results_sha256": hashlib.sha256(formal).hexdigest(),
    })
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
    with tempfile.TemporaryDirectory(prefix="xrpl-legacycheck-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



