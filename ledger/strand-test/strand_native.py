"""Offline single strand and ranking comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../StrandNative.md.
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
    "strand": ("include/xrpl/tx/paths/detail/StrandFlow.h",
        "e6b8d38780d86808e3e07a30996ce0b1865cc52b6fe61c07ef304af811e4c6b5"),
    "distance": ("include/xrpl/ledger/helpers/AMMHelpers.h",
        "b485fbfce027f5864816cfc052f76e7e08e6b448149a818ce808ffc6a3c52a94"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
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
        "single":cut("strand",49,311),
        "upper":cut("strand",355,373),"limit":cut("strand",386,453),
        "prior":cut("strand",471,502),"active":cut("strand",513,619),
        "steps":cut("steps",308,320)+cut("steps",699,711),
        "relative":cut("distance",152,164),"compare":cut("quality",237,265),
    }
    adapter = (HERE / "strand.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["bounds","reverse","resume","debug","activation","fold","round","prior"]
def cases():
    rows=set()
    bits=[0,1]
    def single(group,debug,n,xi=1,xo=0,cap=None,target=11,state=0,
               first=255,op=0,second=255,extra=0):
        rows.add((group,debug,xi,xo,n,int(cap is not None),cap or 0,target,state,first,op,second,extra))
    for debug,n,xi,xo,target,state in itertools.product(bits,range(7),bits,bits,[0,11],range(3)):
        nominal=target+n*(n+1)//2
        for cap in [None,0,max(0,nominal-1),nominal,nominal+1]:
            single(0,debug,n,xi,xo,cap,target,state)
    # Vary a single reverse result. The serial identifies a call, including
    # any retry, and has no relationship to the step's book position.
    for debug,n,xi,xo,cap,op in itertools.product(
            bits,[1,2,3,5],bits,bits,[None,10,14],[1,2,3,4,6,7,8,9]):
        for k in range(n):
            single(1,debug,n,xi,xo,cap,first=k,op=op)
    # Force a limiting call, then change its retry or a later call.
    for debug,n,cap,extra in itertools.product(bits,[2,3,5],[None,8],[1,2,3,4,6,7,8,9]):
        for i in range(n):
            for j in range(i+1,2*n+1):
                single(2,debug,n,cap=cap,first=i,op=1,second=j,extra=extra)
    # Standalone input limit, including dry and mismatched re-execution.
    for debug,n,op in itertools.product(bits,[1,2,5],range(10)):
        for j in range(n,2*n):
            single(2,debug,n,cap=8,first=j,op=op)
    for n,cap,state,op in itertools.product([1,3,5],[None,8],[0,2],[2,5,6,7,8,9]):
        for i in range(n):
            single(3,1,n,cap=cap,state=state,first=(n if cap is None else 2*n)+i,op=op)
    # First activation, explicit push when present, suffix and second activation.
    for n in range(4):
        for orders in itertools.product([0,9,10,11],repeat=n):
            for a,b,split,push in itertools.product([0,10],[0,9],range(n+2),[0,2,9]):
                rows.add((4,2,n,a,b,split,push,*orders))
    def price(group,steps,kind,v2,center=40,remaining=50,target=90,present=1,above=1,meets=0):
        row=(group,3,v2,kind,remaining,target,present,center,above,meets,len(steps))
        for step in steps: row+=step
        rows.add(row)
    options=[(0,7,1,0),(5,0,0,1),(6,10,0,0),(7,3,1,1),(9,12,1,0)]
    for n in range(4):
        for steps,kind,v2 in itertools.product(itertools.product(options,repeat=n),range(3),bits):
            price(5,steps,kind,v2)
    for kind,v2,above,meets,present,center,delta in itertools.product(
            range(3),bits,bits,bits,bits,[1,50,10**9-1,10**9,10**9+1,10**12],[-1,0,1,2,1000]):
        price(6,[(5,7,1,0)],kind,v2,center,center+delta,90,present,above,meets)
    # Only non-native Issue sides can lose LP token authorization.
    assets=[(i,x,base,current) for i,x in [(0,0),(1,1),(1,0)]
            for base,current in itertools.product(bits,bits)]
    for fix,present,expired,funds,a,b in itertools.product(bits,bits,bits,[4,5,6],assets,assets):
        rows.add((7,4,fix,present,expired,5,funds,*a,*b))
    return sorted(rows)
def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the strand fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["Strand","StrandSelect","StrandSelectPrior","StrandSelectFold","StrandSelectLimit"]:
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
    modes=Counter()
    single=Counter()
    rank=Counter()
    limits=Counter()
    prior=Counter()
    for row,line in zip(rows,outputs):
        mode=row[1]
        groups[GROUPS[row[0]]]+=1
        modes[["normal","debug","activate","quality","prior"][mode]]+=1
        out=list(map(int,line.split()))
        if out[0]!=mode:
            raise SystemExit("Wrong strand result mode")
        if mode<2:
            _,success,pay,get,sandbox,used,inactive,overflow,k=out[:9]
            removed=out[9:9+k]
            if removed!=sorted(set(removed)) or bool(success)!=bool(sandbox):
                raise SystemExit("Wrong strand result")
            n=out[9+k]
            pos=10+k
            single["success"]+=success
            single["inactive"]+=inactive
            single["overflow"]+=overflow
            single["removal_ids"]+=k
            single["with_removals"]+=k>0
            single["empty"]+=row[4]==0
            single["direct"]+=row[2]==row[3]==1 and row[4]==2
            for serial in range(n):
                i,d,a,sb,af,present,x,y,count,dry,seq=out[pos:pos+11]
                if serial!=seq or d==2 and not mode:
                    raise SystemExit("Incorrect request sequence")
                single[["reverse","forward","validate"][d]]+=1
                single["input_cap"]+=d==1 and i==0
                single["reverse_retry"]+=serial>0 and d==0 and sb==af==17
                pos+=11
            if out[pos]!=row[4] or len(out)!=pos+1+5*row[4]:
                raise SystemExit("Incorrect cache count")
        elif mode==2:
            n=out[1]
            m=out[2+n]
            if len(out)!=3+n+m:
                raise SystemExit("Incorrect ranking")
            rank["first_count"]+=n
            rank["second_count"]+=m
            rank["first_empty"]+=n==0
            rank["second_empty"]+=m==0
        elif mode==3:
            _,present,q,y=out
            if y>row[4]: raise SystemExit("Result over requested output")
            limits["upper_absent"]+=not present
            limits["reduced_output"]+=y<row[4]
            limits["unchanged_output"]+=y==row[4]
        else:
            prior["affected"]+=out[1]
    return {"cases":len(rows),"groups":dict(groups),"modes":dict(modes),
            "single":dict(single),"limits":dict(limits),"prior":dict(prior),"rank":dict(rank)}

EXPECTED = {
  "cases": 16688,
  "cases_sha256": "eb009a400d7675dee0fadc77922936867d753b3d208839d9fabd8d4fb8f6a518",
  "control_disagreements": {
    "curve": 384,
    "debug_check": 24,
    "debug_funds": 1862,
    "direct": 78,
    "distance": 118,
    "dry": 487,
    "expiry": 311,
    "failed_inactive": 121,
    "fold": 4109,
    "forward_match": 46,
    "input_cap": 117,
    "integral": 40,
    "loss": 11,
    "order": 1992,
    "prior_gate": 311,
    "reset_current": 974,
    "reset_funds": 1094,
    "resume": 1245,
    "retry_match": 34,
    "singleton": 501,
    "tail": 736,
    "tie_limit": 1527
  },
  "groups": {
    "activation": 4776,
    "bounds": 1608,
    "debug": 216,
    "fold": 936,
    "prior": 3456,
    "resume": 2144,
    "reverse": 2112,
    "round": 1440
  },
  "limits": {
    "reduced_output": 770,
    "unchanged_output": 1606,
    "upper_absent": 426
  },
  "modes": {
    "activate": 4776,
    "debug": 3148,
    "normal": 2932,
    "prior": 3456,
    "quality": 2376
  },
  "prior": {
    "affected": 311
  },
  "rank": {
    "first_count": 8304,
    "first_empty": 414,
    "second_count": 3590,
    "second_empty": 2282
  },
  "results_sha256": "0eb01f1b370113ffbbdbda46a2b8dcc6e54144ee185a3b97c440e5ca7b79757c",
  "single": {
    "direct": 156,
    "empty": 192,
    "forward": 9092,
    "inactive": 1085,
    "input_cap": 2056,
    "overflow": 523,
    "removal_ids": 33284,
    "reverse": 21024,
    "reverse_retry": 2276,
    "success": 3378,
    "validate": 6838,
    "with_removals": 5732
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

    phases={}
    for debug in [False,True]:
        indices=[i for i,row in enumerate(rows) if (row[1]==1)==debug]
        data="".join(" ".join(map(str,rows[i]))+"\n" for i in indices).encode("ascii")
        phases[debug]=(indices,data)

    def native(stem,body,debug,opt="-O2"):
        indices,data=phases[debug]
        cpp=tmp/(stem+".cpp")
        binary=tmp/stem
        cpp.write_text(body,encoding="utf-8")
        flags=[] if debug else ["-DNDEBUG"]
        subprocess.run([args.cxx,"-std=c++23",opt,*flags,str(cpp),"-o",str(binary)],env=env,check=True)
        result=subprocess.check_output([str(binary)],env=env,input=data)
        lines=result.decode("ascii").splitlines(keepends=True)
        if len(lines)!=len(indices):
            raise SystemExit(f"{stem}: wrong result count")
        return zip(indices,lines)
    
    formal=subprocess.check_output(
        [args.lean,"--trust=0","-DwarningAsError=true","--run",
         str(HERE/"StrandFixture.lean"),str(inputs)],env=env)
    outputs=formal.decode("ascii").splitlines(keepends=True)
    if len(outputs)!=len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        for debug in phases:
            for index,actual in native("strand"+str(int(debug))+level,source,debug,level):
                if actual!=outputs[index]:
                    raise SystemExit(f"Disagreement at {rows[index]}, C++ {actual!r}, Lean {outputs[index]!r}")
    summary=observations(rows,outputs)
    controls={}
    for name,old,new in [
        ("direct","return strand.size() == 2;","return false;"),
        ("dry","if (strand[i]->isZero(r.second))\n                {\n                    JLOG(j.trace())",
         "if (false)\n                {\n                    JLOG(j.trace())"),
        ("input_cap","*maxIn < get<TInAmt>(r.first)","*maxIn <= get<TInAmt>(r.first)"),
        ("reset_current","sb.emplace(&baseView);\n                    limitingStep = i;",
         "limitingStep = i;"),
        ("reset_funds","afView.emplace(&baseView);","(void)afView;"),
        ("retry_match","if (!strand[i]->equalOut(r.second, stepOut))\n                    {",
         "if (false)\n                    {"),
        ("forward_match","if (!strand[i]->equalIn(r.first, stepIn))","if (false)"),
        ("resume","auto i = limitingStep + 1;","auto i = limitingStep + 2;"),
        ("failed_inactive","return step->inactive();\n        }))","return false;\n        }))"),
        ("debug_check","if (!valid)","if (false)"),
        ("debug_funds","PaymentSandbox checkAfView(&baseView);","PaymentSandbox checkAfView(&*afView);"),
        ("singleton","if (next_.size() > 1)","if (!next_.empty())"),
        ("tie_limit","*qual < *limitQuality","*qual <= *limitQuality"),
        ("order","std::get<Quality>(lhs) > std::get<Quality>(rhs)",
         "std::get<Quality>(lhs) < std::get<Quality>(rhs)"),
        ("tail","std::next(cur_.begin(), i)","cur_.begin()"),
        ("fold","composedQuality(q, *stepQ)","composedQuality(*stepQ,q)"),
        ("curve","qf->combine(*stepQualityFunc);","qf=stepQualityFunc;"),
        ("integral","!qf->satisfiesAvgQ(limitQuality, roundedOut)","true"),
        ("distance","if (withinRelativeDistance(out, remainingOut, Number(1, -9)))","if (false)"),
        ("prior_gate","if (!view.rules().enabled(fixCleanup3_5_0))","if (false)"),
        ("expiry","if (hasExpired(baseView, (*offerSle)[~sfExpiration]))","if (false)"),
        ("loss","lostAuth(takerGets) || lostAuth((*offerSle)[sfTakerPays])","lostAuth(takerGets)")]:
        if source.count(old) != 1:
            raise SystemExit(f"Ambiguous control site {name}")
        changed = native(name,source.replace(old,new),name.startswith("debug_"))
        controls[name] = sum(outputs[i] != line for i,line in changed)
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
    with tempfile.TemporaryDirectory(prefix="xrpl-strand-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



