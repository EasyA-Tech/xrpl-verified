"""Offline direct step execution comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../CreditCheckNative.md.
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
    "direct": ("src/libxrpl/tx/paths/DirectStep.cpp",
        "8d6fcccbc115528352e5d39b0e51265e18e8b6be842c9332eca33c0480bbc4e5"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
    "pay": ("src/libxrpl/tx/paths/PaySteps.cpp",
        "36e31f5020cd437178d95bfb5493184cc13012043e2572e4ffa9b6d66b49e07a"),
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
        "direct":cut("direct",39,417)+cut("direct",478,821),
        "kinds":cut("steps",38,53), "near":cut("pay",35,55), "one":cut("quality",81,81),
        "numberH":cut("numberH",5,988), "number":cut("number",6,1686),
        "constants":cut("st",61,68), "iouH":cut("iouH",25,186),
        "iou":cut("iou",22,218).replace("low.convert_to<std::int64_t>()",
                                       "static_cast<std::int64_t>(low)"),
    }
    adapter = (HERE / "creditcheck.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["rates","limiting","movement","decimal","near"]
LO=10**15
HI=10**16-1
ONE=10**9
U32=2**32-1
ZERO=(0,-100)
UNIT=(LO,-15)
TEN=(LO,-14)
MAX=(HI,80)
MIN=(LO,-96)


def cases():
    rows=set()
    cross=itertools.product
    missing=(0,0,*ZERO,*ZERO,*ZERO)
    empty=(1,0,*ZERO,*ZERO,*ZERO)
    full=(1,1,*MAX,*MAX,*MAX)
    ten=(1,0,*TEN,*TEN,*TEN)
    lines=[(-1,-1,-1,-1),(0,0,0,0),(ONE//2,ONE+1,ONE+2,ONE//4),
           (1500000000,1300000000,700000000,1900000000),(U32,1,U32,1)]
    balances=[(TEN,UNIT),(ZERO,TEN),((-LO,-14),TEN),((-LO,-14),UNIT),((-LO,-15),TEN)]
    # flags: previous, last, crossing, line present, reverse and forward prior debt, send result.
    def put(group,op,scale,rounding,flags,line,bal,prior,amount,
            accounts=(11,30),prev=ONE+7,rate=1250000000,tail=()):
        owed,limit=bal
        rows.add((group,op,scale,rounding,*accounts,flags,prev,rate,*line,
                  *owed,*limit,*prior,*amount,*tail))

    for accounts,flags,line,bal,old in cross([(11,30),(30,11),(11,11)],range(64),lines,
            [balances[0],balances[4]],[missing,full,ten]):
        put(0,0,3,0,flags,line,bal,old,UNIT,accounts)
    # Exercise both sides of the absolute difference and binary64 relative tests.
    edges=[(ZERO,MIN),(ZERO,(LO,-24)),(ZERO,(LO+1,-24)),(UNIT,TEN),(TEN,UNIT),
           ((HI,-17),(LO,-15)),(MIN,(HI,-96)),(TEN,TEN)]
    for base in [LO,8100000000000000,9007199254740991,9100000000000000]:
        for delta in range(-3,4):
            edges.append(((base,-15),(base*101//100+delta,-15)))
    for s,r,(old,new),moved,get in cross(range(4),range(4),edges,[UNIT,TEN],[UNIT,TEN]):
        prior=(1,0,*old,*UNIT,*TEN)
        put(1,1,s,r,0,lines[0],balances[0],prior,new,tail=(*moved,*get,1))
    for flags,line,bal,old,target,op in cross(
            [0,8,9,10,11,23,25,41,57,58,59,68,71,74,127],lines,balances,
            [missing,empty,ten,full],[ZERO,MIN,UNIT,TEN,MAX],range(2,5)):
        if op==3 and old==missing:continue
        put(2,op,3,0,flags,line,bal,old,target)
    for s,r,flags,bal,target,op in cross(range(4),range(4),[9,57,58,59],
            [((HI,-16),TEN),((-LO,-96),TEN),((-HI,-16),UNIT),(ZERO,MAX)],
            [(LO+1,-15),(HI,-15),MAX],range(2,5)):
        put(3,op,s,r,flags,(ONE+1,ONE-1,ONE+2,ONE-2),bal,full,target,
            (30,11),prev=ONE-100,rate=ONE+1)
    # Validation receives the same input as the cached output or a nearby one.
    for base,exponent,shift in cross([LO,8000000000000000,9007199254740993],
            [-96,-21,-20,-15,79],[-2,-1,0,1,2]):
        for q in [base+1,base*1000//999+shift,base*1001//1000+shift]:
            old=(base,exponent)
            put(4,4,3,0,0,lines[0],(MAX,MAX),(1,1,*old,*old,*old),(q,exponent))
        for gap in [-2,-1,1,2]:
            if -96<=exponent+gap<=80:
                old=(base,exponent)
                put(4,4,3,0,0,lines[0],(MAX,MAX),(1,1,*old,*old,*old),(base,exponent+gap))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the direct step execution fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["DirectIou"]:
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
    events=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        op=out[0]
        if op!=row[1] or out[1]==1:
            raise SystemExit("Invalid direct pass response")
        events[["rates","adjust","reverse","forward","validate"][op]]+=1
        if out[1]==2:
            events["overflow"]+=1
            continue
        if op==0:
            events["debt_changed"]+=out[7]!=out[10]
        if op>=2:
            if op==4:events["valid"]+=out[2]
            idx=5 if op==4 else 6
            if out[idx]:
                events["send"]+=out[idx+8]
                events["send_error"]+=out[idx+8] and bool(row[6]&64)
                if out[idx+8] and (out[idx+10:idx+12]!=out[idx+3:idx+5]):
                    raise SystemExit("Sent quantity differs from cache")
    return {"cases":len(rows),"groups":dict(groups),"events":dict(events)}


EXPECTED = {
  "cases": 31209,
  "cases_sha256": "a85a15bde9b2ebb94c323fc31fe49164b13130cef7bf93e24717ac43b9074a13",
  "control_disagreements": {
    "cap": 1616,
    "cross": 4075,
    "debt": 1920,
    "exponent": 9,
    "forward": 792,
    "issuer": 6592,
    "line": 3428,
    "near": 18,
    "out": 427,
    "owed": 3576,
    "redeem": 2624,
    "reverse": 372,
    "side_in": 4044,
    "side_out": 1416,
    "tiny": 32,
    "valid": 248,
    "wide": 320
  },
  "events": {
    "adjust": 2304,
    "debt_changed": 1920,
    "forward": 6393,
    "overflow": 440,
    "rates": 5760,
    "reverse": 8268,
    "send": 13780,
    "send_error": 3192,
    "valid": 1393,
    "validate": 8484
  },
  "groups": {
    "decimal": 2304,
    "limiting": 2304,
    "movement": 20625,
    "near": 216,
    "rates": 5760
  },
  "results_sha256": "9b4b4e79f161ae074fe2cd583de3a2d9f17248d3b7846ec02ec943579a7ee74f"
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
         str(HERE / "CreditCheckFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("creditcheck"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("side_in","if (this->dst_ < this->src_)","if (this->dst_ > this->src_)"),
        ("side_out","if (this->src_ < this->dst_)","if (this->src_ > this->dst_)"),
        ("line","if (!sle)","if (true)"),
        ("cross","return {desired, DebtDirection::Issues};","return maxPaymentFlow(sb);"),
        ("owed","if (srcOwed.signum() > 0)","if (srcOwed.signum() >= 0)"),
        ("debt","if (dir == StrandDirection::Forward && cache_)","if (false)"),
        ("issuer","? transferRate(sb, src_).value : QUALITY_ONE","? QUALITY_ONE : QUALITY_ONE"),
        ("redeem","if (prevStepQIn > srcQOut)","if (false)"),
        ("cap","if (isLast_ && dstQIn > QUALITY_ONE)","if (false)"),
        ("reverse","mulRatio(out, QUALITY_ONE, dstQIn, /*roundUp*/ true)",
         "mulRatio(out, QUALITY_ONE, dstQIn, /*roundUp*/ false)"),
        ("forward","mulRatio(in, QUALITY_ONE, srcQOut, /*roundUp*/ false)",
         "mulRatio(in, QUALITY_ONE, srcQOut, /*roundUp*/ true)"),
        ("tiny","if (diff > smallDiff)","if (diff >= smallDiff)"),
        ("wide","/ double(cache_->in.mantissa())) > 1.01","/ double(cache_->in.mantissa())) > 1.02"),
        ("out","if (fwdOut < cache_->out)","if (true)"),
        ("valid","checkNear(savCache.in, cache_->in)","true"),
        ("near","double const ratTol = 0.001;","double const ratTol = 0.002;"),
        ("exponent","if (actual.exponent() < -20)","if (actual.exponent() <= -20)")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-creditcheck-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



