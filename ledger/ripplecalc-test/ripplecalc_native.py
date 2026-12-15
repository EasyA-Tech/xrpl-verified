"""Offline RippleCalc comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../RippleCalcNative.md.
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
    "call": ("src/libxrpl/tx/paths/RippleCalc.cpp",
        "f09712da86601a6c37ae24c05d7ae009c8ebbf61243a970cc1e9923ea2266e88"),
    "header": ("include/xrpl/tx/paths/RippleCalc.h",
        "94b2bb531d7b088c52017cf84f1c1c1e8a0c81efa94f954099396a62f2e37b8f"),
    "asset": ("include/xrpl/protocol/Asset.h",
        "01d9586da2e977e63127b1f69087934479dc276d232dfac8f88cc2f188a66638"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
    "ratio": ("src/libxrpl/protocol/Quality.cpp",
        "50084253886010b09e65fdb992707d95d89329e9ce7c9a019af04f4010c706d1"),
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
        "call":cut("call",20,115), "header":cut("header",17,114),
        "same":cut("asset",285,305), "ter":cut("ter",22,383)+cut("ter",685,690),
        "mode":cut("steps",41,41), "amounts":cut("quality",27,69),
        "ratio":cut("ratio",21,23),
    }
    adapter = (HERE / "ripplecalc.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["assets","flags","publication"]


def cases():
    rows=set()
    cross=itertools.product
    assets=range(1,9)
    for a,b,src,sign,opt in cross(assets,assets,[11,31,32,33,34],range(3),[0,1,5,8,16]):
        rows.add((0,a,b,src,sign,opt,1,10,42319,0,0))
    for a,b,sign,opt,p,d,q in cross([1,2,4],[1,6,7],range(3),range(17),
            range(3),[0,1,702],[0,85123,2**64-1]):
        rows.add((1,a,b,31,sign,opt,p,d,q,1,2))
    for a,b,sign,result,removed in cross(assets,assets,range(3),range(5),range(3)):
        rows.add((2,a,b,33,sign,15,2,1,7181,result,removed))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the RippleCalc fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["RippleCalculate"]:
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
    codes=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        if out[0]!=row[0]:raise SystemExit("Wrong result group")
        events["quality"]+=out[14]
        events["implicit"]+=not out[15+out[14]]
        events["no_options"]+=row[5]==0
        keys=row[-1] if row[-2]!=4 else 0
        code=out[-15-keys]
        codes[str(code)]+=1
        events["child_applied"]+=out[-2-keys]==701
        events["exceptions"]+=code==144
        if out[-1-keys]!=keys:raise SystemExit("Wrong removable set size")
    return {"cases":len(rows),"groups":dict(groups),"events":dict(events),"codes":dict(codes)}


EXPECTED = {
  "cases": 20073,
  "cases_sha256": "a2f39d144524b343bdd95f1924ea932e0e969a1985a4ce0caaff28a2932e2f61",
  "codes": {
    "-94": 576,
    "0": 5376,
    "101": 12969,
    "128": 576,
    "144": 576
  },
  "control_disagreements": {
    "child": 14121,
    "currency": 469,
    "default": 1689,
    "domain": 15942,
    "exception": 576,
    "issuer": 784,
    "mode": 20073,
    "order": 3864,
    "partial": 18384,
    "quality": 3864,
    "token": 50,
    "zero": 534
  },
  "events": {
    "child_applied": 19497,
    "exceptions": 576,
    "implicit": 534,
    "no_options": 1689,
    "quality": 3864
  },
  "groups": {
    "assets": 4800,
    "flags": 12393,
    "publication": 2880
  },
  "results_sha256": "d176bb36578252c7489bf1b304cfae9be3b9193fb4583ebb9833be0e939ca1aa"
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
         str(HERE / "RippleCalcFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("ripplecalc"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("default","? true : pInputs->defaultPathsAllowed","? false : pInputs->defaultPathsAllowed"),
        ("partial","? false : pInputs->partialPaymentAllowed","? false : !pInputs->partialPaymentAllowed"),
        ("quality","saMaxAmountReq > beast::kZero","saMaxAmountReq >= beast::kZero"),
        ("order","getRate(amount.out, amount.in)","getRate(amount.in, amount.out)"),
        ("zero","saMaxAmountReq >= beast::kZero","saMaxAmountReq > beast::kZero"),
        ("issuer","saMaxAmountReq.getIssuer() != uSrcAccountID","false"),
        ("currency","issLhs.currency == issRhs.currency","issLhs == issRhs"),
        ("token","issLhs.getMptID() == issRhs.getMptID()","issLhs.issuer == issRhs.issuer"),
        ("mode","OfferCrossing::No,","OfferCrossing::Yes,"),
        ("domain","                domainID,","                std::nullopt,"),
        ("exception","exceptResult.setResult(tecINTERNAL);","exceptResult.setResult(tecPATH_DRY);"),
        ("child","flowSB.apply(view);","if(isTesSuccess(flowOut.result()))flowSB.apply(view);")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-ripplecalc-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



