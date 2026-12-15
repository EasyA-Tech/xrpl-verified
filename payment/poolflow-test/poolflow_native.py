"""Offline typed AMM liquidity comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../PoolFlowNative.md.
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
    "liquidityH": ("include/xrpl/tx/paths/AMMLiquidity.h",
        "7851e5b95bec15a5f7ece9a47fda4d20e02b4d329573099236033884be84545f"),
    "liquidity": ("src/libxrpl/tx/paths/AMMLiquidity.cpp",
        "1ca13acb67697bddc473d74c7e756a785118d806906fcad66fd5397c89cf9afa"),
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
        "ctx":cut("context",16,97),
        "liquidity":cut("liquidityH",34,132)+cut("liquidity",30,221),
    }
    adapter = (HERE / "poolflow.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter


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
    for name in ["PoolFlow"]:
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


def cases():
    rows = []
    for i,o in itertools.product(range(3), repeat=2):
        if not (i or o):
            continue
        def add(g,s=0,r=0,fee=0,k=0,a=0,c=0,q=101,t=0,m=0,f=1,h=0,bi=90000,bo=180000):
            rows.append((g,s,r,i,o,100000,200000,bi,bo,fee,k,a,c,q,t,m,f,h))
        for s,r,fee in itertools.product(range(4),range(4),(0,1000)):
            for k in (0,1,2,6,14,29,30):
                add(1,s,r,fee,k,m=1)
                add(1,s,r,fee,k,m=1,c=102,q=101+r%3)
            add(2,s,r,fee)
            add(2,s,r,fee,c=102,q=101+r%3)
        for t,f,h,c,q in itertools.product(range(6),range(2),range(2),(99,100,102),(101,102,103)):
            add(3,t=t,f=f,h=h,c=c,q=q)
        for k,a in itertools.product((0,29,30),range(32)):
            add(4,k=k,a=a,c=100)
        for bi,bo,m in itertools.product((-1,0,1,4,90000),(-1,0,1,4,180000),range(2)):
            add(5,bi=bi,bo=bo,m=m)
        for k in range(31):
            add(6,k=k,m=1,fee=250)
    return rows


def observations(rows,outputs):
    return {"cases":len(rows),"groups":dict(Counter(str(r[0]) for r in rows)),
            "outcomes":dict(Counter(o.split()[5] for o in outputs))}


EXPECTED = {
  "cases": 7240,
  "cases_sha256": "9ad2e42075e5b2d351a4b124d0fc6825f4f834777b4c38a0103fb9499a1adb06",
  "control_disagreements": {
    "cap": 728,
    "compare": 320,
    "cut": 434,
    "fib": 1928,
    "fixed": 136,
    "initial": 2456,
    "price": 48,
    "strict": 72,
    "threshold": 56,
    "update": 7240
  },
  "groups": {
    "1": 3584,
    "2": 512,
    "3": 1728,
    "4": 768,
    "5": 400,
    "6": 248
  },
  "outcomes": {
    "-1": 144,
    "0": 4143,
    "1": 2953
  },
  "results_sha256": "48541b0948488f8c1efcd0b5dac5972b8489a68f7873e1c015c5e2219441e35a"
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
         str(HERE / "PoolFlowFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("poolflow"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("cap","ammIters_ >= kMaxIterations","ammIters_ >= kMaxIterations - 1"),
        ("update","if (ammUsed_)","if (!ammUsed_)"),
        ("price","spotPriceQ <= clobQuality","spotPriceQ < clobQuality"),
        ("fib","curIters() - 1","curIters()"),
        ("cut","Number{99, -2}","Number{98, -2}"),
        ("threshold","withinRelativeDistance(spotPriceQ","false && withinRelativeDistance(spotPriceQ"),
        ("fixed","view.rules().enabled(fixAMMv1_2)","false"),
        ("initial","Number(5) / 20000","Number(5) / 10000"),
        ("compare","Quality{amounts} < clobQuality","Quality{amounts} <= clobQuality"),
        ("strict","Quality{maxAMMOffer->amount()} > *clobQuality","Quality{maxAMMOffer->amount()} >= *clobQuality")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-poolflow-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



