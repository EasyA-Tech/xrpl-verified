"""Offline payment sandbox comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../SandboxNative.md.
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
    "sandbox": ("src/libxrpl/ledger/PaymentSandbox.cpp",
        "9d9a8e0efd195299cdf0ce10f594ce69a0155a1cd657d4bf2250a95a148ebdfe"),
    "header": ("include/xrpl/ledger/PaymentSandbox.h",
        "52a2ac06fad289e14ac4b2aeb2a9aa499968663d27f2dd31799370f0cf11847d"),
    "count": ("include/xrpl/ledger/OwnerCounts.h",
        "adde131eff8baddb5eaaa569202ad0cdfff189734bd2fb7fb2bb8829b064cf2f"),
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
        "owner":cut("count",14,20)+cut("count",33,68),
        "header":cut("header",22,251), "sandbox":cut("sandbox",24,469),
    }
    adapter = (HERE / "sandbox.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["iou","mpt","owner","mixed","bounds"]
U32=2**32-1
MAX=2**63-1


def cases():
    rows=set()
    cross=itertools.product
    def put(group,stack,a=11,b=30,c=19,issue=(2,30),x=40,y=50,cur=(4,2,1)):
        data=[group,len(stack),a,b,c,*issue,x,y,*cur]
        for layer in stack:
            data.append(len(layer))
            for e in layer:data.extend(e)
        rows.add(tuple(data))
    def iou(a,b,n,o,c=19):return (0,a,b,c,n,o)
    def token(a,b,n,h,o,s=2,i=30):return (1,a,b,s,i,n,h,o)
    def own(a,p,q):return (3,a,*p,*q)
    def self(n,o):return (2,2,30,n,o)
    for (a,b,c),x,forward,reverse,s1,s2 in cross(
            [(11,30,19),(30,11,19),(11,0,0),(0,11,0)],[-10,0,8,40],
            [0,3,17],[0,7],[-21,0,14],[-19,2,70]):
        left=iou(a,b,forward,s1,c)
        right=iou(b,a,reverse,s2,c)
        old=iou(a,b,3,80,c)
        for stack in [[[left,right,old]],[[right,left],[old]],[[left],[right],[old]]]:
            put(0,stack,a,b,c,x=x)
    postings=[token(30,11,9,18,44),token(11,30,7,40,30),token(30,12,0,14,31),
              token(12,30,8,23,-4),self(11,100),self(6,8),
              token(11,30,19,50,50,s=3),token(30,11,5,24,7)]
    for trio,(a,b),amount in cross(itertools.product(postings,repeat=3),
            [(11,30),(11,12)],[-5,10,60]):
        p,q,r=trio
        for stack in [[[p,q,r]],[[p],[q,r]],[[p],[q],[r]]]:
            put(1,stack,a,b,y=amount)
    counts=[(0,0,0),(2,0,0),(2,1,1),(2,2,2),(3,1,0),(1,0,1),(U32,1,1),(U32,0,U32)]
    for a,b,c,cur in cross(counts,counts,counts,[(0,0,0),(1,0,1),(U32,0,0)]):
        x=own(11,a,b)
        y=own(11,b,c)
        z=own(30,c,a)
        put(2,[[x,y,z]],cur=cur)
        put(2,[[x],[y,z]],cur=cur)
    blocks=[[],[iou(11,30,7,52),token(30,11,9,10,14),own(11,counts[1],counts[2])],
            [self(5,20),token(11,30,4,50,70),iou(30,11,2,-12)],
            [token(11,31,3,21,50,i=31),iou(11,30,3,24,c=17),own(30,counts[4],counts[5])],
            [iou(11,12,3,-4),token(12,30,5,40,47),own(11,counts[0],counts[3])]]
    for stack,(b,c,i) in cross(itertools.product(blocks,repeat=4),[(30,19,30),(12,19,30),(30,17,31)]):
        put(3,stack,b=b,c=c,issue=(2,i))
    # Large debits and starting amounts, without 64-bit overflow in any operation.
    for n,h,y in cross([0,1,MAX//2,MAX-1,MAX],[0,1,MAX],[0,1,MAX]):
        p=token(11,30,n,h,MAX)
        q=token(30,11,MAX-n,h,MAX)
        for stack in [[[p,q,self(n,MAX)]],[[p],[self(n,MAX)],[q]]]:
            put(4,stack,y=y)
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the payment sandbox fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["Sandbox"]:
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
        depth=row[1]
        out=list(map(int,line.split()))
        if out[0]!=depth:
            raise SystemExit("Incorrect stack depth")
        p=1
        first=out[1:13]
        events["merges"]+=depth-1
        for level in range(depth):
            snap=out[p:p+12]
            events["snapshots"]+=1
            events["self_above_current"]+=snap[5]>max(row[8],0)
            events["self_differs_issuer"]+=snap[4]!=snap[5]
            if min(snap[2:6])<0:
                raise SystemExit("Negative MPT adjustment")
            if level+1==depth:
                events["hooks_changed_after_merges"]+=first!=snap
            p+=12
            p+=1+3*out[p]
            if out[p]:
                p+=4
                for _ in range(2):
                    p+=1+2*out[p]
            else:p+=1
            p+=1+3*out[p]
        if p!=len(out):
            raise SystemExit("Unexpected adjustment response length")
    return {"cases":len(rows),"groups":dict(groups),"events":dict(events)}


EXPECTED = {
  "cases": 16845,
  "cases_sha256": "90f565a8a9579ae4fa8869875fae6de16c090b869afcd30731888061f4596525",
  "control_disagreements": {
    "apply": 5620,
    "credit": 972,
    "debit": 288,
    "holder": 270,
    "issuer_hook": 3860,
    "key": 2884,
    "merge_holder": 1442,
    "merge_iou": 1202,
    "merge_mpt": 2514,
    "merge_owner": 711,
    "merge_self": 2550,
    "min": 1340,
    "orientation": 2385,
    "owner": 2032,
    "self": 672,
    "self_hook": 8162,
    "sponsored": 208,
    "tie": 2093,
    "xrp": 1116
  },
  "events": {
    "hooks_changed_after_merges": 3264,
    "merges": 19059,
    "self_above_current": 9132,
    "self_differs_issuer": 19072,
    "snapshots": 35904
  },
  "groups": {
    "bounds": 90,
    "iou": 2592,
    "mixed": 1875,
    "mpt": 9216,
    "owner": 3072
  },
  "results_sha256": "7cc5aaa559e32d4e8d8a3650ad742c5d44274594bb7f0d284dfc6eec72c8be11"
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
         str(HERE / "SandboxFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("sandbox"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("key","return std::make_tuple(a2, a1, c);","return std::make_tuple(a1, a2, c);"),
        ("orientation","v.lowAcctOrigBalance = -preCreditSenderBalance;","v.lowAcctOrigBalance = preCreditSenderBalance;"),
        ("debit","v.lowAcctDebits += amount;","v.lowAcctDebits = amount;"),
        ("owner","auto const v = std::max(cur, next);","auto const v = next;"),
        ("sponsored","static_cast<std::int64_t>(owner) - sponsored + sponsoring",
         "static_cast<std::int64_t>(owner) + sponsoring"),
        ("tie","if (auto cmp = sponsored <=> o.sponsored;","if (auto cmp = o.sponsored <=> sponsored;"),
        ("min","std::min({amount, lastBal - delta, minBal});\n    adjustedAmt.get",
         "std::min(amount, lastBal - delta);\n    adjustedAmt.get"),
        ("xrp","if (isXRP(issuer) && adjustedAmt < beast::kZero)","if (false)"),
        ("credit","v.credit += mptAmtVal;","v.credit = mptAmtVal;"),
        ("holder","v.holders[sender].debit += mptAmtVal;","v.holders[sender].debit = mptAmtVal;"),
        ("self","i->second.selfDebit += amount;","i->second.selfDebit = amount;"),
        ("issuer_hook","delta += adj->credit;","delta += adj->selfDebit;"),
        ("self_hook","selfDebited += adj->selfDebit;","selfDebited += adj->credit;"),
        ("merge_iou","toVal.highAcctDebits += fromVal.highAcctDebits;","(void)0;"),
        ("merge_mpt","toVal.credit += fromVal.credit;","(void)0;"),
        ("merge_holder","toVal.holders[k].debit += v.debit;","(void)0;"),
        ("merge_self","toVal.selfDebit += fromVal.selfDebit;","(void)0;"),
        ("merge_owner","toVal = std::max(toVal, fromVal);","toVal = fromVal;"),
        ("apply","tab_.apply(to.tab_);","(void)0;")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-sandbox-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



