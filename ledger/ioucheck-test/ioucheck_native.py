"""Offline issued-currency arithmetic comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../IouCheckNative.md.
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
        "constants":cut("st",61,68), "iouH":cut("iouH",25,186),
        "iou":cut("iou",22,218).replace("low.convert_to<std::int64_t>()",
                                       "static_cast<std::int64_t>(low)"),
    }
    adapter = (HERE / "ioucheck.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["constructor","arith","alignment","ratio","random","cusp"]
LO=10**15
HI=10**16-1
I64=2**63-1
U32=2**32-1


def cases():
    rows=set()
    cross=itertools.product
    mantissas=[0,1,9,LO-1,LO,LO+1,HI,HI+1,10**16+5,10**16+15,10**16+16,
               10**17-5,10**18,10**18+499,10**18+500,10**18+501,
               9223372036854775500,I64-1,I64]
    for s,r in cross(range(4),range(4)):
        for m,e,sign in cross(mantissas,[-500,-100,-99,-97,-96,-95,-81,-1,0,78,79,80,81,95,500],[-1,1]):
            rows.add((0,0,s,r,m*sign,e,0,0,0))
        samples=[(0,-100)]+[(m*sign,e) for m,e,sign in cross(
            [LO,HI],[-96,-15,0,80],[-1,1])]+[(LO+1,0),(HI-1,0)]
        for op,(m,e),(n,k) in cross([1,2,3],samples,samples):
            rows.add((1,op,s,r,m,e,n,k,0))
        for m,n,gap,sign in cross([LO,LO+1,9223372036854775,HI],
                [LO,5000000000000000,5000000000000001,HI],[1,2,3,4,14,15,16,17,19,20,40],[-1,1]):
            for a in [-1,1]:
                rows.add((2,1,s,r,m*sign,0,n*a,-gap,0))
        ratios=[(0,0),(1,0),(0,1),(1,1),(1,2),(1,3),(2,3),(7,9),(9,7),(3,2),
                (1,10**9),(10**9,1),(10**9,10**9+1),(10**9+1,10**9),
                (U32,1),(1,U32),(U32,U32-1),(U32-1,U32)]
        for m,e,sign,(num,den),up in cross([LO,LO+1,HI],[-96,-15,80],[-1,1],ratios,range(2)):
            rows.add((3,4,s,r,m*sign,e,num,den,up))
        # Put the intermediate sum against the 2^63 boundary and decimal carries.
        for major,suffix,sgn in cross([9223372036854775,HI],
                [8049,8050,8060,8069,8070,8071,8075,8076,8080,8085,8090,8100,9994,9995,9999],[-1,1]):
            rows.add((5,1,s,r,major*sgn,0,suffix*10**12*sgn,-16,0))
            rows.add((5,2,s,r,major*sgn,0,-suffix*10**12*sgn,-16,0))
        # Deterministic integer recurrence independent of the Python random module.
        seed=90211
        def value(modulus):
            nonlocal seed
            seed=(seed*48271)%2147483647
            return seed*modulus//2147483647
        for i in range(144):
            m=(LO+value(HI-LO+1))*(-1 if value(2) else 1)
            e=value(177)-96
            n=(LO+value(HI-LO+1))*(-1 if value(2) else 1)
            k=value(177)-96
            rows.add((4,1+i%2,s,r,m,e,n,k,0))
            rows.add((4,4,s,r,m,e,value(U32+1),value(U32+1),value(2)))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the IOU arithmetic fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["IouAmount"]:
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
    distinct={}
    modes={}
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        op,*out=map(int,line.split())
        if op!=row[1]:
            raise SystemExit("Wrong result mode")
        if op==3:
            results["less"]+=out[2]
            results["equal"]+=out[3]
            continue
        key=(op,*row[4:])
        modes.setdefault((op,row[3],*row[4:]),{})[row[2]]=tuple(out)
        distinct.setdefault(key,set()).add(tuple(out))
        if out[0]==1:
            if op!=4 or row[7]!=0:raise SystemExit("Unexpected division error")
            results["division"]+=1
        elif out[0]==2:results["overflow"]+=1
        else:
            _,m,e=out
            if (m,e)!=(0,-100) and not (LO<=abs(m)<=HI and -96<=e<=80):
                raise SystemExit("Noncanonical IOU result")
            results["zero" if m==0 else ("negative" if m<0 else "positive")]+=1
    return {"cases":len(rows),"groups":dict(groups),"results":dict(results),
            "scale_differences":{str(i):sum(t[i]!=t[i+1] for t in modes.values()) for i in range(3)},
            "different_across_profiles":sum(len(v)>1 for v in distinct.values())}


EXPECTED = {
  "cases": 54368,
  "cases_sha256": "f597df9cc2dc95e39c7caa3a659d4023bfdf6ce12660c702ebb6d9b4228d18c3",
  "control_disagreements": {
    "compare": 5472,
    "directed": 3696,
    "division": 2304,
    "minimum": 208,
    "minus": 6679,
    "nearest": 172,
    "negative": 1728,
    "overflow": 9312,
    "positive": 1600,
    "scale": 3456,
    "shrink": 128,
    "underflow": 6565
  },
  "different_across_profiles": 1769,
  "groups": {
    "alignment": 11264,
    "arith": 17328,
    "constructor": 8880,
    "cusp": 1920,
    "random": 4608,
    "ratio": 10368
  },
  "results": {
    "division": 1152,
    "equal": 304,
    "less": 2736,
    "negative": 19392,
    "overflow": 3472,
    "positive": 20592,
    "zero": 3984
  },
  "results_sha256": "17a2c53c92fc3aab138e604558758788bfad533d4a00e4208868adec1fc193cf",
  "scale_differences": {
    "0": 350,
    "1": 0,
    "2": 375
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
         str(HERE / "IouCheckFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("ioucheck"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("overflow","if (exponent_ > kMaxExponent)","if (exponent_ >= kMaxExponent)"),
        ("underflow","if (exponent_ < kMinExponent)","if (exponent_ <= kMinExponent)"),
        ("compare","return Number{*this} < Number{other};","return Number{other} < Number{*this};"),
        ("minus","*this += -other;","*this += other;"),
        ("nearest","return Round::Even;","return Round::Up;"),
        ("directed","if (mode == RoundingMode::TowardsZero)","if (mode == RoundingMode::TowardsZero || mode == RoundingMode::Upward)"),
        ("division","if (den == 0u)","if (den <= 1u)"),
        ("scale","auto const roomToGrow = kFl64 - kLoG10Ceil(low);","auto const roomToGrow = 0;"),
        ("shrink","hasRem = bool(sav - low * kPowerTable[mustShrink]);","hasRem = false;"),
        ("positive","if (roundUp && !neg)","if (false)"),
        ("negative","if (!roundUp && neg)","if (false)"),
        ("minimum","return IOUAmount::minPositiveAmount();","return result;")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-ioucheck-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



