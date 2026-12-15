"""Offline direct-step admission comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../DirectCheckNative.md.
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
    "end": ("src/libxrpl/tx/paths/DirectStep.cpp",
        "8d6fcccbc115528352e5d39b0e51265e18e8b6be842c9332eca33c0480bbc4e5"),
    "check": ("include/xrpl/tx/paths/detail/StepChecks.h",
        "3498f5807a44767402494c9bdbbfd91c9e474883f6a67fd94902574508bb3ca1"),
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
    for name in ["lsfRequireAuth","lsfHighAuth","lsfLowAuth","lsfHighNoRipple","lsfLowNoRipple",
                 "lsfGlobalFreeze","lsfHighFreeze","lsfLowFreeze","lsfHighDeepFreeze","lsfLowDeepFreeze"]:
        value,=re.findall(r"LSF_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",raw["ledger"].decode())
        constants+=f"constexpr U32 {name}={value};\n"
    parts={
        "end":"".join(cut("end",a,b) for a,b in
            [(39,51),(90,120),(138,148),(178,179),(188,245),(273,296),(331,339),(419,474),(823,973)]),
        "mode":cut("steps",41,41), "helpers":cut("check",18,95),
        "ledger":constants,"ter":cut("ter",22,383)+cut("ter",685,690),
    }
    adapter = (HERE / "directcheck.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["shape","freeze","ripple","authorization","credit","lp"]


def cases():
    rows=set()
    cross=itertools.product
    orders=[(11,30),(30,11)]
    # mask bits 0..4 are last, source, destination, outgoing line, incoming line.
    # bits 5..9 are require-auth, raw zero, cleanup, source AMM, LP transfer error.
    # bits 10..12 are membership in source, destination and book sets.
    for (src,dst),mode,prev,last,present,seen in cross(
            orders+[(11,11),(0,30),(30,0)],range(3),range(8),range(2),range(2),range(8)):
        m=28+last+2*present+(seen<<10)
        rows.add((0,mode,src,dst,prev,m,0,0,0,1,10))
    # Every freeze observation in both account orders. Include the sole-step exception.
    for (src,dst),prev,last,fields,freeze,transfer in cross(
            orders,[0,1],range(2),range(4),range(512),range(2)):
        m=2+last+(fields<<2)+(transfer<<9)
        rows.add((1,transfer,src,dst,prev,m,freeze,0,0,1,10))
    # All combinations of the two line-presence bits and both NoRipple sides.
    for (src,dst),mode,prev,present,l in cross(orders,range(3),[2,3,4],range(4),range(64)):
        m=6+(present<<3)
        rows.add((2,mode,src,dst,prev,m,0,l,0,1,10))
    # Balance field's zero predicate and observed (possibly adjusted) credit are distinct.
    for (src,dst),mode,prev,fields,l,owed in cross(
            orders,range(3),[0,1,5,6,7],range(4),range(16),[-1,0,1]):
        m=30+(fields<<5)
        rows.add((3,mode,src,dst,prev,m,0,l,0,owed,1))
    for (src,dst),mode,prev,owed,limit in cross(
            orders,range(3),[0,2,5],[-101,-100,-99,-1,0,1,100],[0,1,99,100,101]):
        m=30+(64 if owed==0 else 0)
        rows.add((4,mode,src,dst,prev,m,0,0,0,owed,limit))
    for (src,dst),mode,prev,fields,auth,late in cross(
            orders,range(3),[0,2,5],range(8),range(4),[0,8,104,1032,2056]):
        m=22+(fields<<7)+late
        rows.add((5,mode,src,dst,prev,m,0,0,auth,0,1))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the direct step fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["RouteDirect"]:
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
    checks=Counter()
    events=Counter()
    ripple=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        mode,code,built,source,destination,no_ripple,*details=map(int,line.split())
        if mode!=row[1] or built!=(code==0):
            raise SystemExit("Inconsistent step construction")
        if built and details!=[int(mode==0),row[2],row[3]]:
            raise SystemExit("Unexpected construction details")
        checks[str(code)]+=1
        events[["payment","buy","sell"][mode]]+=built
        events["source_inserted_destination_duplicate"]+=code==-290 and row[5]&3072==2048 and source
        events["late_error"]+=code!=0 and row[5]&3072==0 and source and destination
        if row[0]==2:ripple[str(no_ripple)]+=1
    return {"cases":len(rows),"groups":dict(groups),"check":dict(checks),
            "no_ripple":dict(ripple),"events":dict(events)}


EXPECTED = {
  "cases": 50486,
  "cases_sha256": "b3dfb5f62162a692561b080234e7370386332b2d51085acabb60ed826404c7c7",
  "check": {
    "-290": 1188,
    "-291": 2304,
    "-90": 792,
    "-94": 24392,
    "-95": 312,
    "-96": 768,
    "0": 13324,
    "128": 482,
    "134": 96,
    "135": 96,
    "144": 432,
    "145": 6300
  },
  "control_disagreements": {
    "amm": 144,
    "auth": 240,
    "book": 48,
    "book_side": 504,
    "both": 576,
    "cleanup": 192,
    "deep": 3384,
    "dry": 422,
    "exception": 6572,
    "freeze": 1128,
    "incoming": 288,
    "outgoing": 288,
    "policy": 9420,
    "same": 24091,
    "seen": 21674,
    "transfer": 6300,
    "zero": 240
  },
  "events": {
    "buy": 6758,
    "late_error": 7906,
    "payment": 3904,
    "sell": 2662,
    "source_inserted_destination_duplicate": 444
  },
  "groups": {
    "authorization": 5760,
    "credit": 630,
    "freeze": 32768,
    "lp": 2880,
    "ripple": 4608,
    "shape": 3840
  },
  "no_ripple": {
    "-90": 288,
    "-94": 3456,
    "0": 864
  },
  "results_sha256": "1318eab98754fa481aa2a7c33b211d0990bf9844266510820654ff9c22f16663"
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
         str(HERE / "DirectCheckFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("directcheck"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("same","if (src_ == dst_)","if (src_ >= dst_)"),
        ("exception","if (!(ctx.isLast && ctx.isFirst))","if (true)"),
        ("freeze","(dst > src) ? lsfHighFreeze","(dst < src) ? lsfHighFreeze"),
        ("deep","sle->isFlag(lsfHighDeepFreeze) || sle->isFlag(lsfLowDeepFreeze)","false"),
        ("transfer","canTransferLPToken(ctx.view, src_, dst_, dst_)","tesSUCCESS"),
        ("incoming","(cur > prev) ? lsfHighNoRipple","(cur < prev) ? lsfHighNoRipple"),
        ("outgoing","(cur > next) ? lsfHighNoRipple","(cur < next) ? lsfHighNoRipple"),
        ("both","lsfLowNoRipple) &&","lsfLowNoRipple) ||"),
        ("book","if (book->out.get<Issue>() != srcIssue)","if (false)"),
        ("seen","ctx.seenDirectAssets[1].insert(dstIssue)","ctx.seenDirectAssets[1].insert(srcIssue)"),
        ("cleanup","if (ctx.view.rules().enabled(fixCleanup3_5_0))","if (false)"),
        ("amm","bool const fromAmm = sleSrc->isFieldPresent(sfAMMID);","bool const fromAmm = false;"),
        ("auth","(src_ > dst_) ? lsfHighAuth","(src_ < dst_) ? lsfHighAuth"),
        ("zero","(*sleLine)[sfBalance] == beast::kZero","true"),
        ("book_side","(src_ > dst_) ? lsfHighNoRipple","(src_ < dst_) ? lsfHighNoRipple"),
        ("dry","if (-owed >= limit)","if (-owed > limit)"),
        ("policy","if (ctx.offerCrossing != OfferCrossing::No)","if (false)")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-directcheck-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



