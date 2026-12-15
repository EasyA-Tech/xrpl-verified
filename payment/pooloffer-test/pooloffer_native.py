"""Offline typed AMM offer comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../PoolOfferNative.md.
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
    "context": ("include/xrpl/tx/transactors/dex/AMMContext.h",
        "6fd34d89538da3037eed1a519884f7624a540e7ba2d002ad01426f4b828921ac"),
    "offerH": ("include/xrpl/tx/paths/AMMOffer.h",
        "e2e204c1e40dfc676a96748f4cb3ef349e5ff37f280770758039c919cf74b495"),
    "offer": ("src/libxrpl/tx/paths/AMMOffer.cpp",
        "2bef8e30e6acaf822a8e408e899c09845993a4b080d972e100c4294aea5faa2a"),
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
        "ctx":cut("context",16,97), "dist":cut("amm",152,164),
        "offerH":cut("quality",81,81)+cut("offerH",28,108)+cut("offerH",124,144),
        "offer":cut("offer",25,163),
    }
    adapter = (HERE / "pooloffer.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["consume","multi","relative","limits"]


def cases():
    rows=set()
    cross=itertools.product
    kinds=[(a,b) for a,b in cross(range(3),range(3)) if a or b]
    for s,(ki,ko) in cross(range(4),kinds):
        for ci,co,t in cross([0,1,4,9,10,11],[0,1,7,11,12,13],[0,37,1000]):
            rows.add((0,s,(ci+co)%4,ki,ko,10,12,100,200,ci,co,101,t,0,0,0,0))
        for fixed,up,throw,(ci,co),q in cross(range(2),range(2),range(2),
                [(0,0),(1,1),(9,11),(10,12),(10,13),(11,12)],[101,151]):
            rows.add((1,s,0,ki,ko,10,12,100,200,ci,co,q,9,1,fixed,up,throw))
        # With zero input, product loss fraction equals output / reserve.
        # Quantities straddle the strict 1e-7 tolerance on each side.
        for r,size,d in cross(range(4),[1,10,1000000],[-2,-1,0,1,2]):
            b=10**7*size+d
            rows.add((2,s,r,ki,ko,10,size,17,b,0,size,101,0,0,0,0,0))
            rows.add((2,s,r,ki,ko,size,size,b,b,size,size,101,0,1,1,0,0))
        for b in [1,10,1001,10**9,10**15-1]:
            for a,x,t in cross([1,33,10**15-1],[0,1,b//2,b-1,b],[0,1000]):
                rows.add((3,s,2,ki,ko,a,b,a,b,x,x,101,t,0,0,1,0))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the typed pool offer fixture."""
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
    for name in ["PoolOffer"]:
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
    for row,line in zip(rows,outputs):
        values=list(map(int,line.split()))
        group,multi,tag,pay,get=values[:5]
        if group!=row[0] or multi!=row[13]:
            raise SystemExit("Wrong group or curve")
        groups[GROUPS[group]]+=1
        results["multi"]+=multi
        idx=5
        for name in ["in","out"]:
            ok=values[idx]
            results["limit_"+name+"_error"]+=1-ok
            idx+=5 if ok else 1
        inv,ok,used,count=values[idx:]
        if used!=ok or count!=ok:
            raise SystemExit("Wrong consumed state or iteration count")
        results["consume"]+=ok
        results["consume_throw"]+=1-ok
        results["invariant_"+str(inv)]+=1
    return {"cases":len(rows),"groups":dict(groups),"results":dict(results)}


EXPECTED = {
  "cases": 14592,
  "cases_sha256": "e9eda0e3c89ada66104b606cbf61b91eebb23091ab1f6de25be9f1fcef95b614",
  "control_disagreements": {
    "consume_in": 3296,
    "consume_out": 5344,
    "difference": 3360,
    "fixed": 2688,
    "flag": 11168,
    "in_ceil": 2688,
    "in_fee": 1952,
    "out_ceil": 3456,
    "out_fee": 1792,
    "quality": 4992,
    "rates": 14592,
    "strict": 384,
    "sum": 4128,
    "threshold": 1152,
    "used": 11168
  },
  "groups": {
    "consume": 3456,
    "limits": 4224,
    "multi": 3072,
    "relative": 3840
  },
  "results": {
    "consume": 11168,
    "consume_throw": 3424,
    "invariant_0": 6784,
    "invariant_1": 7808,
    "limit_in_error": 1536,
    "limit_out_error": 1616,
    "multi": 4992
  },
  "results_sha256": "bc0a9a85e38801150a0bc717d02fd8c5b0d320809b7a7c104dab8a84d547d140"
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
         str(HERE / "PoolOfferFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("pooloffer"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("consume_in","if (consumed.in > amounts_.in || consumed.out > amounts_.out)\n        Throw","if (consumed.in >= amounts_.in || consumed.out > amounts_.out)\n        Throw"),
        ("consume_out","if (consumed.in > amounts_.in || consumed.out > amounts_.out)\n        Throw","if (consumed.in > amounts_.in || consumed.out >= amounts_.out)\n        Throw"),
        ("flag","consumed_ = true;","consumed_ = false;"),
        ("used","ammLiquidity_.context().setAMMUsed();","ammLiquidity_.context().clear();"),
        ("quality","if (ammLiquidity_.multiPath())\n        return QualityFunction","if (false)\n        return QualityFunction"),
        ("threshold","Number{1, -7}","Number{1, -6}"),
        ("strict","return ((max - min) / max) < dist;","return ((max - min) / max) <= dist;"),
        ("sum","balances_.in + consumed.in","balances_.in"),
        ("difference","balances_.out - consumed.out","balances_.out"),
        ("fixed","rules && rules->enabled(fixReducedOffersV2)","false"),
        ("out_ceil","ceilOutStrict(offerAmount, limit, roundUp)","ceilOutStrict(offerAmount, limit, !roundUp)"),
        ("in_ceil","ceilInStrict(offerAmount, limit, roundUp)","ceilInStrict(offerAmount, limit, !roundUp)"),
        ("out_fee","swapAssetOut(balances_, limit, ammLiquidity_.tradingFee())","swapAssetOut(balances_, limit, 0)"),
        ("in_fee","swapAssetIn(balances_, limit, ammLiquidity_.tradingFee())","swapAssetIn(balances_, limit, 0)"),
        ("rates","return {ofrInRate, QUALITY_ONE};","return {ofrInRate, ofrOutRate};")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-pooloffer-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



