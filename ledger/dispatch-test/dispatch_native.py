"""Offline payment asset dispatch comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../DispatchNative.md.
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
    "flow": ("src/libxrpl/tx/paths/Flow.cpp",
        "09b5cff5845968591ba79a1885ce3c9483158d67b8dc1dd95446025bd8f99cee"),
    "ripple": ("include/xrpl/tx/paths/RippleCalc.h",
        "94b2bb531d7b088c52017cf84f1c1c1e8a0c81efa94f954099396a62f2e37b8f"),
    "amount": ("include/xrpl/protocol/AmountConversions.h",
        "f18cfe54538e303765730e5703facafc370ba26fcdb231997b8c1fd0dbed4cfc"),
    "visitor": ("include/xrpl/protocol/Concepts.h",
        "0336b5ab6f2bebe644b88d1af0ed3c2d6d1b7010790b83ea075fe356dab42051"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "asset": ("include/xrpl/protocol/Asset.h",
        "01d9586da2e977e63127b1f69087934479dc276d232dfac8f88cc2f188a66638"),
    "issue": ("include/xrpl/protocol/Issue.h",
        "2f9ca987af52f6cabd23de114ccb37bfd469bce471c9549a1789cffb76f4b040"),
    "issueCpp": ("src/libxrpl/protocol/Issue.cpp",
        "78f4b4eab9ec377fe25f48ed4b931cf4ad559cf2f4faccea59ccaee842658b59"),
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
        "dispatch":cut("flow",22,148),
        "output":cut("ripple",41,72),
        "visitor":cut("visitor",39,84),
        "amounts":cut("amount",22,29)+cut("amount",37,50)+cut("amount",58,63)+cut("amount",251,276),
        "mode":cut("steps",41,41),
        "ter":cut("ter",22,383)+cut("ter",685,690),
        "issue":cut("issue",17,27)+cut("issue",41,42)+"};\n"+cut("issue",78,82)+
                cut("issue",107,112)+cut("issue",124,128)+cut("issueCpp",53,57),
        "asset":cut("asset",23,30)+cut("asset",51,75)+cut("asset",111,130)+"""    template<class T>bool holds()const{return std::holds_alternative<T>(issue_);}
    template<class T>T const& get()const{return std::get<T>(issue_);}
};
"""+
                cut("asset",214,227)+cut("asset",307,311),
    }
    adapter = (HERE / "dispatch.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["assets","paths","construction","publication"]
def cases():
    rows=set()
    sources=range(6)
    targets=range(1,6)
    for src,dst,account,mask,mode,slots,negative in itertools.product(
            sources,targets,[20,31],range(8),range(3),[0,1,2,4],[0,1]):
        if not src and negative: continue
        rows.add((0,src,dst,account,0,mask,mode,0,0,negative,0,slots,1,0,0))
    for src,dst,path,mask,mode,q,domain in itertools.product(
            [0,1,3,5],[1,2,4],range(3),range(8),range(3),[0,100],[0,90]):
        rows.add((1,src,dst,21,path,mask,mode,q,domain,0,0,2,1,1,2))
    for src,dst,path,builder,slots in itertools.product(
            sources,targets,range(3),[1,2,3],[0,1,2]):
        rows.add((2,src,dst,27,path,6,2,110,90,0,builder,slots,1,0,2))
    for src,dst,magnitude,result,keys in itertools.product(
            sources,targets,range(4),range(4),range(3)):
        rows.add((3,src,dst,25,2,7,1,91,92,0,0,1,magnitude,result,keys))
    return sorted(rows)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the dispatch fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["FlowInterface"]:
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
    pairs=Counter()
    codes=Counter()
    counts=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        pos=9+3*out[8]
        paths=out[pos]
        pos+=1
        for _ in range(paths): pos+=1+4*out[pos]
        pos+=6
        built=out[pos]
        pos+=1
        counts["with_paths"]+=paths>0
        counts["with_send_max"]+=out[8]
        counts["implicit_source"]+=not out[8]
        counts["failed_construction"]+=bool(built)
        if not built:
            slots=out[pos+1]
            pos+=2+slots
            a,b,multi,magnitude,exponent,partial,mode,limit,capped=out[pos:pos+9]
            pairs[str(a)+str(b)]+=1
            counts["multi"]+=multi
            counts["single"]+=slots==1
            counts["empty"]+=slots==0
            if multi!=(slots>1) or capped!=out[8]:
                raise SystemExit("Incorrect dispatch context")
            pos+=9+6*capped
        code=out[pos]
        codes[str(code)]+=1
        view,n=out[pos+13:pos+15]
        keys=out[pos+15:]
        if len(keys)!=n or keys!=sorted(set(keys)) or (code==0 and keys):
            raise SystemExit("Unexpected publication of marked offers")
        if view!=(701 if code==0 else 17):
            raise SystemExit("Unexpected surviving view")
        counts["applied"]+=view==701
        counts["published_removals"]+=n>0
        counts["published_keys"]+=n
        counts["negative_input"]+=out[pos+5]
        counts["negative_output"]+=out[pos+11]
    return {"cases":len(rows),"groups":dict(groups),"pairs":dict(pairs),
            "status":dict(codes),"events":dict(counts)}

EXPECTED = {
  "cases": 16266,
  "cases_sha256": "da5d2b81dd11aa1dd2392d20a2e34c31751a7f791a3a1fd532735317a3e150e6",
  "control_disagreements": {
    "amm_source": 16266,
    "default": 16266,
    "domain": 3978,
    "error": 810,
    "explicit_source": 10944,
    "exponent": 9120,
    "implicit_issuer": 768,
    "implicit_mpt": 768,
    "limit": 3168,
    "multi": 4080,
    "owner": 16266,
    "partial": 15456,
    "publish": 10920,
    "removals": 4176,
    "send_asset": 11484,
    "sign": 288
  },
  "events": {
    "applied": 10920,
    "empty": 2640,
    "failed_construction": 810,
    "implicit_source": 2199,
    "multi": 8736,
    "negative_input": 360,
    "negative_output": 360,
    "published_keys": 7992,
    "published_removals": 4176,
    "single": 4080,
    "with_paths": 4284,
    "with_send_max": 14067
  },
  "groups": {
    "assets": 10560,
    "construction": 810,
    "paths": 3456,
    "publication": 1440
  },
  "pairs": {
    "00": 1248,
    "01": 1152,
    "02": 1152,
    "10": 1152,
    "11": 2784,
    "12": 2016,
    "20": 1152,
    "21": 2016,
    "22": 2784
  },
  "results_sha256": "8506dc69e9ec4026583fe47a4b426e318ddf8be3d5061d24ebcad35816cdc7a9",
  "status": {
    "-290": 270,
    "-291": 270,
    "-395": 360,
    "0": 10920,
    "101": 3816,
    "128": 360,
    "133": 270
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
         str(HERE / "DispatchFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("dispatch"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("explicit_source","return sendMax->asset();","return deliver.asset();"),
        ("implicit_issuer","return Issue(issue.currency, src);","return Issue(issue.currency,dst);"),
        ("implicit_mpt","MPTIssue const&) { return deliver.asset();","MPTIssue const&) { return Asset(xrpIssue());"),
        ("send_asset","sendMaxAsset = sendMax->asset();","sendMaxAsset = deliver.asset();"),
        ("amm_source","AMMContext ammContext(src, false);","AMMContext ammContext(dst,false);"),
        ("default","        defaultPaths,\n        ownerPaysTransferFee,","        !defaultPaths,\n        ownerPaysTransferFee,"),
        ("owner","        ownerPaysTransferFee,\n        offerCrossing,","        !ownerPaysTransferFee,\n        offerCrossing,"),
        ("domain","        domainID,\n        j);","        std::nullopt,\n        j);"),
        ("error","result.setResult(toStrandsTer);","result.setResult(tecPATH_DRY);"),
        ("multi","strands.size() > 1","strands.size() >= 1"),
        ("partial","                    partialPayment,","                    !partialPayment,"),
        ("limit","                    limitQuality,\n                    sendMax,","                    std::nullopt,\n                    sendMax,"),
        ("publish","f.sandbox->apply(sb);","(void)sb;"),
        ("removals","result.removableOffers = std::move(f.removableOffers);","(void)f.removableOffers;"),
        ("sign","bool const isNeg = iou.signum() < 0;","bool const isNeg = false;"),
        ("exponent","asset, umant, iou.exponent(), isNeg","asset, umant, 0, isNeg")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-dispatch-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



