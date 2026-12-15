"""Offline typed AMM swap arithmetic comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../PoolSwapNative.md.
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
    "amm": ("include/xrpl/ledger/helpers/AMMHelpers.h",
        "b485fbfce027f5864816cfc052f76e7e08e6b448149a818ce808ffc6a3c52a94"),
    "core": ("include/xrpl/protocol/AMMCore.h",
        "6b1295e1418ee2279fc153de39d8fdeee0dac70a44472fe3e701ee1d23f21f70"),
    "amount": ("include/xrpl/protocol/AmountConversions.h",
        "f18cfe54538e303765730e5703facafc370ba26fcdb231997b8c1fd0dbed4cfc"),
    "math": ("include/xrpl/basics/MathUtilities.h",
        "5e5ce5e05b9faca40f4f6b54299aa37dc27c4503e1464a1ec865f74a685078f2"),
    "mptCpp": ("src/libxrpl/protocol/MPTAmount.cpp",
        "1c888d9a80b9f9bb4c7362388e0333a801e411996ce6a1cc990f20019396b0c6"),
    "xrp": ("include/xrpl/protocol/XRPAmount.h",
        "d63a0be2583b45edeade3e3bbe711dac4b8e580a0c8e662c92a35260e5552f4f"),
    "xrpCpp": ("src/libxrpl/protocol/XRPAmount.cpp",
        "7939c6c27edfde15a877957875ab6d7a9b4448564af85441eb0830706a9d0373"),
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
        "mpt":cut("mpt",19,138)+cut("mptCpp",12,68),
        "xrp":cut("xrp",25,166)+"};\n"+cut("xrpCpp",12,52),
        "math":cut("math",12,65), "amounts":cut("quality",27,69),
        "casts":cut("amount",152,216)+cut("amount",224,249),
        "swap":cut("core",22,22)+cut("core",91,95)+cut("amm",395,501),
    }
    adapter = (HERE / "poolswap.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["small","bounds","scale","fib","generated"]
CAP=[(10**17,0),(2**63-1,0),(10**16-1,80)]


def zero(k):
    return (0,-100 if k==2 else 0)


def value(k,n):
    if not n:return zero(k)
    if k!=2:return (n,0)
    shift=16-len(str(n))
    return (n*10**shift,-shift)


def edges(k):
    m,e=CAP[k]
    lo=(10**15,-96) if k==2 else (1,0)
    big=[(m-1,e),CAP[k]]
    if k==2:
        big += [(10**15,-30),(10**15+1,-16),(10**15+5,0),(m,-15)]
    else:
        big += [(10**16-1,0),(10**16+1,0),(10**16+5,0),(10**16+15,0)]
    return [zero(k),lo,value(k,1),value(k,3),value(k,1000),*big]


def cases():
    rows=set()
    cross=itertools.product
    kinds=[(a,b) for a,b in cross(range(3),range(3)) if a or b]
    fees=[0,1,37,1000]
    for s,(ki,ko),op in cross(range(4),kinds,[0,1]):
        k=ko if op else ki
        for (a,b),x,t in cross([(0,0),(0,3),(2,0),(2,3),(10,20),(1000,999),(1000,1000)],
                [0,1,2,3,10,19,20,21,998,999,1000],fees):
            rows.add((0,op,s,x%4,ki,ko,*value(ki,a),*value(ko,b),*value(k,x),t))
        for i,j,t in cross(range(11),range(11),[0,1000]):
            a=edges(ki)[i]
            b=edges(ko)[j]
            x=edges(k)[(i*3+j*5)%11]
            rows.add((1,op,s,j%4,ki,ko,*a,*b,*x,t))
        for i in range(11):
            rows.add((1,op,s,0,ki,ko,*edges(ki)[i],*edges(ko)[i],*edges(k)[i],1))
        seed=30143
        def rand(n):
            nonlocal seed
            seed=seed*48271%2147483647
            return seed*n//2147483647
        def part(z):
            if z!=2:return (rand(CAP[z][0]+1),0)
            return (10**15+rand(9*10**15),rand(177)-96)
        for i in range(96):
            rows.add((4,op,s,i%4,ki,ko,*part(ki),*part(ko),*part(k),rand(1001)))
    for s,r,k in cross(range(4),range(4),range(3)):
        for a in edges(k)+[value(k,n) for n in [99,100,101,3999,4000,4001]]:
            for op in [2,3]:
                rows.add((2,op,s,r,k,1,*a,0,0,0,0,0))
            for factor in [1,2,3,55,377,10946,514229,832040]:
                rows.add((3,4,s,r,k,1,*a,0,0,factor,0,0))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the typed pool swap fixture."""
    def directory(name):
        if (proofs / (name + ".lean")).is_file():
            return proofs
        return HERE.parent.parent / "ledger" / "proofs"
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (directory(name) / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["PoolSwap"]:
        collect(name)
    output = tmp / "olean"
    output.mkdir()
    env = dict(os.environ, TMPDIR=str(tmp), LEAN_PATH=str(output))
    def compile_one(name):
        result = subprocess.run(
            [lean, "--trust=0", "-DwarningAsError=true", "-o",
             str(output / (name + ".olean")), name + ".lean"],
            cwd=directory(name), env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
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
    scale={}
    ops=Counter()
    for row,line in zip(rows,outputs):
        g,op,s,r,ki,ko=row[:6]
        group,m,e=map(int,line.split())
        if group!=g or m < -1:
            raise SystemExit("Wrong group or sign")
        groups[GROUPS[group]]+=1
        ops[["swap_in","swap_out","initial","max_out","sequence"][op]]+=1
        scale.setdefault((*row[:2],*row[3:]),{})[s]=(m,e)
        k=ko if op==0 else ki
        if m==-1:
            results["swap_error" if op<2 else "scale_error"]+=1
        elif (m,e)==zero(k):results["zero"]+=1
        elif (m,e)==CAP[k]:results["maximum"]+=1
        elif k==2:
            if not 10**15<=m<10**16 or not -96<=e<=80:
                raise SystemExit("Noncanonical IOU")
            results["iou"]+=1
        elif e==0 and m<2**63:
            results["integral"]+=1
        else:
            raise SystemExit("Noncanonical integral result")
    return {"cases":len(rows),"groups":dict(groups),"results":dict(results),
            "operations":dict(ops),
            "scale_differences":{str(i):sum(t[i]!=t[i+1] for t in scale.values()) for i in range(3)},
            "different_across_scales":sum(len(set(t.values()))>1 for t in scale.values())}


EXPECTED = {
  "cases": 49864,
  "cases_sha256": "7d6060605a86fad0350d3e8cbbeb1336564ecd9ce18101a5cab33e46f51314d6",
  "control_disagreements": {
    "convert_in": 6085,
    "convert_out": 3621,
    "difference_out": 1079,
    "fee": 8978,
    "fee_out": 3393,
    "max": 12112,
    "mode": 405,
    "product_in": 1719,
    "product_out": 1552,
    "ratio_in": 2286,
    "ratio_out": 2294,
    "sum_in": 1596,
    "tie": 19
  },
  "different_across_scales": 2835,
  "groups": {
    "bounds": 16168,
    "fib": 6272,
    "generated": 6144,
    "scale": 1568,
    "small": 19712
  },
  "operations": {
    "initial": 784,
    "max_out": 784,
    "sequence": 6272,
    "swap_in": 21012,
    "swap_out": 21012
  },
  "results": {
    "integral": 16580,
    "iou": 10356,
    "maximum": 12216,
    "scale_error": 964,
    "swap_error": 176,
    "zero": 9572
  },
  "results_sha256": "5deb6e087f8a430b3bc79abe4f3a386867f1f8a6d901ae380019ed4f26551df7",
  "scale_differences": {
    "0": 2816,
    "1": 202,
    "2": 1
  }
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
         str(HERE / "PoolSwapFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("poolswap"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("fee","Number{tfee} / kAuctionSlotFeeScaleFactor","Number{0}"),
        ("product_in","Number::RoundingMode::Upward);\n    auto const numerator = pool.in * pool.out;\n    auto const fee","Number::RoundingMode::Downward);\n    auto const numerator = pool.in * pool.out;\n    auto const fee"),
        ("sum_in","Number::RoundingMode::Downward);\n    auto const denom = pool.in +","Number::RoundingMode::Upward);\n    auto const denom = pool.in +"),
        ("ratio_in","Number::RoundingMode::Upward);\n    auto const ratio = numerator / denom;\n\n    Number::setround","Number::RoundingMode::Downward);\n    auto const ratio = numerator / denom;\n\n    Number::setround"),
        ("convert_in","swapOut, Number::RoundingMode::Downward","swapOut, Number::RoundingMode::Upward"),
        ("product_out","Number::RoundingMode::Upward);\n    auto const numerator = pool.in * pool.out;\n\n","Number::RoundingMode::Downward);\n    auto const numerator = pool.in * pool.out;\n\n"),
        ("difference_out","Number::RoundingMode::Downward);\n    auto const denom = pool.out -","Number::RoundingMode::Upward);\n    auto const denom = pool.out -"),
        ("max","return toMaxAmount<TIn>(getAsset(pool.in));","return toAmount<TIn>(getAsset(pool.in),0);"),
        ("ratio_out","Number::RoundingMode::Upward);\n    auto const ratio = numerator / denom;\n    auto const numerator2","Number::RoundingMode::Downward);\n    auto const ratio = numerator / denom;\n    auto const numerator2"),
        ("fee_out","auto const swapIn = numerator2 / feeMult;","auto const swapIn = numerator2;"),
        ("convert_out","swapIn, Number::RoundingMode::Upward","swapIn, Number::RoundingMode::Downward"),
        ("mode","if (asset.integral())\n        Number::setround(mode);","if (false)\n        Number::setround(mode);"),
        ("tie","return Round::Even;","return Round::Up;")]:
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
    model.add_argument("--proof-dir", type=Path, default=HERE.parent,
                       help="Directory to compile imports from, defaults to the package proofs")
    parser.add_argument("--cxx", default="clang++", help="C++23 compiler executable")
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--release", type=Path, help="Pinned source checkout root")
    sources.add_argument(
        "--archive", type=Path, default=HERE.parent.parent / "ledger" / "sources" / "xrpl-3.5.0.tar.gz",
        help="Pinned source archive, defaults to the package snapshot",
    )
    args = parser.parse_args()
    path = shutil.which(args.lean)
    if not path:
        raise SystemExit("Cannot find lean")
    args.lean = str(Path(path).absolute())
    with tempfile.TemporaryDirectory(prefix="xrpl-poolswap-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



