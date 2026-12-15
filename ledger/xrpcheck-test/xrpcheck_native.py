"""Offline XRP endpoint comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../XrpCheckNative.md.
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
    "end": ("src/libxrpl/tx/paths/XRPEndpointStep.cpp",
        "b72c16096699eb929e69eeb54e9c69b2526d5bba25acf3a257921d47cf57e026"),
    "check": ("include/xrpl/tx/paths/detail/StepChecks.h",
        "3498f5807a44767402494c9bdbbfd91c9e474883f6a67fd94902574508bb3ca1"),
    "count": ("include/xrpl/ledger/OwnerCounts.h",
        "adde131eff8baddb5eaaa569202ad0cdfff189734bd2fb7fb2bb8829b064cf2f"),
    "fees": ("include/xrpl/protocol/Fees.h",
        "d3af630fd78776569a02492ae2655859ccf41415cb2b8739c8c7569b6fdf617b"),
    "root": ("src/libxrpl/ledger/helpers/AccountRootHelpers.cpp",
        "ef89398aceb734e9759b32785d772732f2c6423f8981b574b83a277281569857"),
    "ledger": ("include/xrpl/protocol/LedgerFormats.h",
        "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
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
    constants=""
    for name in ["lsfGlobalFreeze","lsfHighFreeze","lsfLowFreeze","lsfHighDeepFreeze","lsfLowDeepFreeze"]:
        value,=re.findall(r"LSF_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",raw["ledger"].decode())
        constants+=f"constexpr U32 {name}={value};\n"
    parts={
        "end":cut("end",34,374)+cut("end",378,389)+cut("end",393,414),
        "mode":cut("steps",41,41),"owner":cut("count",14,68),
        "freeze":cut("check",18,67),"fees":cut("fees",105,109),
        "liquid":cut("root",54,121)+cut("root",268,298),
        "ledger":constants,"ter":cut("ter",22,383)+cut("ter",685,690),
    }
    adapter = (HERE / "xrpcheck.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["build","freeze","reserve","movement","equality"]
def cases():
    bits=[0,1]
    rows=set()
    for account,mask,z in itertools.product([0,7],range(512),[0,1,6,24,96,480]):
        rows.add((0,0,account,mask,z))
    for (src,dst),present,line,z in itertools.product([(11,10),(10,11)],bits,bits,range(512)):
        rows.add((1,1,src,dst,present,line,z))
    top=2**32-1
    owner_cases=[(0,0,0),(1,0,0),(2,1,3),(3,3,0),(top,0,0),(top,1,2),(top,top,top)]
    for present,pseudo,sponsored,sa,(owner,covered,covering),adj in itertools.product(
            bits,bits,bits,[0,1,top],owner_cases,[-2**31,-1,0,1,2**31-1]):
        for balance in [0,99,100,101,149,150,151,10**12]:
            rows.add((2,2,present,pseudo,sponsored,sa,owner,covered,covering,balance,100,50,adj))
    for cross,last,op,funds,request,sent,cached in itertools.product(
            bits,bits,range(3),[0,1,10,11,2**63-1],[0,1,9,10,11,12,2**63-1],bits,
            [None,0,1,10,11,2**63-1]):
        if op==1 and cached is None: continue
        rows.add((3,3,cross,last,op,funds,request,sent,int(cached is not None),cached or 0))
    for args in itertools.product(bits,bits,[7,8],bits,bits,[7,8]):
        rows.add((4,4,*args))
    return sorted(rows)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the XRP endpoint fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["XrpEndpointLiquid"]:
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
    build=Counter()
    freeze=Counter()
    events=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        if out[0]!=row[1]:
            raise SystemExit("Wrong result mode")
        if out[0]==0:
            build[str(out[1])]+=1
            events["reduced"]+=out[2] and out[-1]==-1
        if out[0]==1: freeze[str(out[1])]+=1
        if out[0]==2:
            if not 0<=out[1]<=row[9]: raise SystemExit("Overstated liquidity")
            events["positive"]+=out[1]>0
        if out[0]==3:
            op=row[4]
            events[["reverse","forward","validate"][op]]+=1
            if op==2:
                events["valid"]+=out[1]
                events["valid_mismatch"]+=out[1] and row[6]!=row[9]
            else:
                events["send_failed"]+=not row[7]
                events["clipped"]+=out[6]<row[6]
        if out[0]==4:
            events["equal"]+=out[1]
    return {"cases":len(rows),"groups":dict(groups),"build":dict(build),
            "freeze":dict(freeze),"events":dict(events)}

EXPECTED = {
  "build": {
    "-290": 288,
    "-291": 3456,
    "-94": 448,
    "-96": 1536,
    "0": 288,
    "144": 128
  },
  "cases": 21784,
  "cases_sha256": "e1ea428511c00cdfcac28c1dc5a9a44cfe18f27716b71cfb44e1b091d0884af8",
  "control_disagreements": {
    "covered": 85,
    "deep": 660,
    "equality": 8,
    "forward": 320,
    "index": 432,
    "issue": 36,
    "lp": 364,
    "middle": 384,
    "mismatch": 920,
    "mpt": 28,
    "pseudo": 1407,
    "reduction": 287,
    "repeat": 576,
    "reverse": 384,
    "side": 188,
    "sponsor": 186,
    "validation": 320
  },
  "events": {
    "clipped": 704,
    "equal": 8,
    "forward": 1400,
    "positive": 1835,
    "reduced": 64,
    "reverse": 1680,
    "send_failed": 1540,
    "valid": 1080,
    "valid_mismatch": 920,
    "validate": 1680
  },
  "freeze": {
    "-94": 2404,
    "0": 1620,
    "144": 72
  },
  "groups": {
    "build": 6144,
    "equality": 64,
    "freeze": 4096,
    "movement": 4760,
    "reserve": 6720
  },
  "results_sha256": "929160b386e8ac759ee640d76cd5f0afb3db1a749ffba23450f97755d00e62cd"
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
         str(HERE / "XrpCheckFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("xrpcheck"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("index","auto const issuesIndex = isLast_ ? 0 : 1;","auto const issuesIndex = isLast_ ? 1 : 0;"),
        ("repeat","if (!ctx.seenDirectAssets[issuesIndex].insert(xrpIssue()).second)","if (false)"),
        ("middle","if (!ctx.isFirst && !ctx.isLast)","if (false)"),
        ("issue","if (!ctx.view.exists(keylet::trustLine(acc, issue)))","if (false)"),
        ("mpt","if (!ctx.view.exists(keylet::mptoken(issue.getMptID(), acc)))","if (false)"),
        ("side","(dst > src) ? lsfHighFreeze","(dst < src) ? lsfHighFreeze"),
        ("deep","sle->isFlag(lsfHighDeepFreeze) || sle->isFlag(lsfLowDeepFreeze)","false"),
        ("lp","if (view.rules().enabled(fixFrozenLPTokenTransfer))","if (false)"),
        ("pseudo","auto const reserve = isPseudoAccount(sle)","auto const reserve = false"),
        ("sponsor","(isSponsored ? 0 : 1)","1"),
        ("covered","static_cast<std::int64_t>(owner) - sponsored + sponsoring",
         "static_cast<std::int64_t>(owner) + sponsoring"),
        ("reduction","confineOwnerCount(view.ownerCountHook(id, OwnerCounts(sle)).count(), ownerCountAdj)",
         "confineOwnerCount(view.ownerCountHook(id, OwnerCounts(sle)).count(),0)"),
        ("reverse","isLast_ ? out : std::min(balance, out)","out"),
        ("forward","isLast_ ? in : std::min(balance, in)","in"),
        ("validation","if (!isLast_ && balance < xrpIn)","if (balance < xrpIn)"),
        ("mismatch","if (xrpIn != *cache_)","if (xrpIn != *cache_)return {false,in};if(false)"),
        ("equality","lhs.acc_ == rhs.acc_ && lhs.isLast_ == rhs.isLast_","lhs.acc_ == rhs.acc_")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-xrpcheck-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



