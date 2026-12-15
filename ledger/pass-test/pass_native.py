"""Offline BookStep integral pass comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../PassNative.md.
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
    "book": ("src/libxrpl/tx/paths/BookStep.cpp",
        "f2981e5235ea0e763b0ce66ffb6fe09f0ffb71e856cdf53105d3b5c43a73ced2"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
    "arithmetic": ("include/xrpl/basics/MathUtilities.h",
        "5e5ce5e05b9faca40f4f6b54299aa37dc27c4503e1464a1ec865f74a685078f2"),
    "xrp": ("include/xrpl/protocol/XRPAmount.h",
        "d63a0be2583b45edeade3e3bbe711dac4b8e580a0c8e662c92a35260e5552f4f"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "mpt": ("include/xrpl/protocol/MPTAmount.h",
        "23438f4e1b901d8c008205b4e5d5686b6a0cb7a4fc6ba9c52b770b8170fe921e"),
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
    def ratio(k,start,end):
        kind=k.upper()+"Amount::value_type"
        return cut(k,start,end).replace(f"r.convert_to<{kind}>()",f"static_cast<{kind}>(r)")
    parts={
        "counter":cut("book",61,61),"decl":cut("book",182,195)+cut("book",262,269),
        "limits":cut("book",693,769),"consume":cut("book",1107,1131),
        "passes":cut("book",1282,1642),
        "step":cut("steps",511,525)+cut("steps",547,554)+cut("steps",561,570),
        "add":cut("arithmetic",16,25),
        "amounts":cut("quality",27,67),"one":cut("quality",81,81),
        "ter":cut("ter",22,383),
        "ratio":ratio("mpt",154,176)+ratio("xrp",269,291),
    }
    adapter = (HERE / "pass.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["limits","sequence","correction","validity","sum","arithmetic","budget"]
ONE=10**9
CAP=2**63-1
PAIRS=[(0,1),(1,0),(1,1)]
def item(x,y,ri=ONE,ro=ONE,limited=0,fully=0,sx=None,gives=None,key=None):
    # Prepared fee quantities are observations. Overflow cases supply an already
    # bounded step or charge to exercise the reduction inside the callback.
    if sx is None: sx=(x*ri+ONE-1)//ONE
    if gives is None: gives=(y*ro+ONE-1)//ONE
    assert 0<x<=CAP and 0<y<=CAP and 0<sx<=CAP and 0<gives<=CAP
    return (key,x,y,sx,y,gives,ri,ro,limited,fully)

def cases():
    rows=set()
    bits=[0,1]
    def add(group,mode,pair,target,items,cache=(CAP,CAP),rules=3,inactive=0,count=None):
        assert mode!=1 or cache
        if count is None: count=len(items)
        assert len(items)<=count<=1000
        row=(group,mode,*pair,rules,target,int(cache is not None),*(cache or (0,0)),inactive,count,len(items))
        for i,a in enumerate(items):
            row+=(a[0] if a[0] is not None else 101+i,*a[1:])
        rows.add(row)
    # End before, at and after the remaining amount. Fees apply only to MPTs.
    for mode,pair,fee,limited,fully in itertools.product(range(3),PAIRS,range(3),bits,bits):
        ri=[ONE,1250000000,1000000001][fee] if pair[0] else ONE
        ro=[ONE,1500000000,1000000001][fee] if pair[1] else ONE
        for x,y in [(1,7),(7,1),(5,7),(99,101)]:
            a=item(x,y,ri,ro,limited,fully)
            limit=a[4] if mode==0 else a[3]
            for target in sorted({0,1,limit//2,limit-1,limit,limit+1,2*limit}):
                add(0,mode,pair,target,[a,item(4,4)])
    # Duplicate values and out-of-order quantities in both accumulators.
    for mode,pair,limited,fully,order in itertools.product(
            range(3),PAIRS,bits,bits,itertools.permutations([(5,2),(3,5),(5,5)])):
        items=[item(x,y,limited=limited if i==1 else 0,fully=fully,key=0 if i==0 else None)
               for i,(x,y) in enumerate(order)]
        for target in [3,5,6,11,12,13,14]:
            add(1,mode,pair,target,items)
    # Restrict cache correction to the last candidate. The cached output
    # always covers the preceding uses, so remainingOut is nonnegative.
    for mode,pair,pre,limited,fully,delta in itertools.product(
            [1,2],PAIRS,bits,bits,bits,[-1,0,1]):
        ri=1250000000 if pair[0] else ONE
        ro=1300000000 if pair[1] else ONE
        a=item(5,11,ri,ro,limited,fully)
        for target in [2,3,5,6,7,8]:
            for output in [0,1,4,5,6,8,9,10,11]:
                budget=target+pre*3
                cache=(budget+delta,output+pre*7)
                add(2,mode,pair,budget,[item(3,7)]*pre+[a],cache)
    for pair,mode,target,old in itertools.product(PAIRS,[0,2],[0,2,3,6,20],
            [None,(0,0),(3,7),(3,8),(2,7),(6,14),(7,14),(6,13)]):
        for size in [0,1,2]:
            add(3,mode,pair,target,[item(3,7)]*size,old)
    # Exact signed maximum and checked accumulator overflow are distinct
    # from per-callback multiplication errors.
    for mode,pair,rules,margin,amount in itertools.product(
            range(3),PAIRS,range(4),[0,1,2],[1,2,3]):
        extra=(amount,2) if not mode else (2,amount)
        near=(CAP-margin,2) if not mode else (2,CAP-margin)
        for order in [[near,extra],[extra,near]]:
            for target in [3,4,5]:
                add(4,mode,pair,target,[item(*p) for p in order],rules=rules)
    # Per-offer ratio overflow before and after a retained prefix, including
    # forward cache correction and two skipped candidates in sequence.
    for rules,pre,repeat,margin in itertools.product(range(4),bits,[1,2],[-1,0,1,2]):
        high=(CAP*2)//3+margin
        head=[item(2,3)]*pre
        tail=[item(1,1)]
        bad=item(100,CAP,ro=1500000000,gives=CAP)
        add(5,0,(0,1),high+pre*3,head+[bad]*repeat+tail,rules=rules)
        cost=item(CAP,100,ri=1500000000,sx=CAP)
        add(5,0,(1,0),98+margin+pre*3,head+[cost]*repeat+tail,rules=rules)
        for mode in [1,2]:
            add(5,mode,(0,1),97+margin+pre*2,head+[bad]*repeat+tail,rules=rules)
            staged=item(CAP-20,100,ri=1500000000,sx=CAP-10)
            add(5,mode,(1,0),CAP-10+pre*2,head+[staged]*repeat+tail,
                cache=(CAP,97+margin+pre*3),rules=rules)
    for mode,pair,initial,count in itertools.product(range(3),PAIRS,bits,[0,1,999,1000]):
        add(6,mode,pair,100,[item(3,7)] if count else [],inactive=initial,count=count)
        if count>1:
            add(6,mode,pair,2000,[item(i%5+1,i%3+3) for i in range(70)],inactive=initial,count=count)
    return sorted(rows)
def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the integral pass fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["StepCache"]:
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
    pairs=Counter()
    totals=Counter()
    validity=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        mode,status,x,y,cache,ci,co,used,dry,more,skipped=out[:11]
        if mode!=row[1] or status not in (0,1,2):
            raise SystemExit("Unexpected pass result")
        modes[["reverse","forward","validFwd"][mode]]+=1
        pairs[str(row[2])+str(row[3])]+=1
        totals["uncaught_arithmetic"]+=status==1
        totals["uncaught_dry"]+=status==2
        totals["skipped"]+=skipped
        totals["with_skips"]+=skipped!=0
        totals["inactive"]+=dry
        totals["budget_limit"]+=used==1000
        totals["with_cache"]+=cache
        totals["stopped"]+=not more
        if mode==2:
            validity["no_cache"]+=not row[6]
            validity["success"]+=x
            validity["failed_with_output"]+=not x and y>0
            validity["failed_zero"]+=not x and y==0 and status==0
            validity["uncaught_arithmetic"]+=status==1
            if status==2:
                raise SystemExit("validFwd leaked a dry error")
        pos=11+skipped
        taken=out[pos]
        totals["consumptions"]+=taken
        totals["with_consumption"]+=taken>0
        if len(out)!=pos+1+taken*6:
            raise SystemExit("Bad consumption trace")
        amounts=[out[i:i+6] for i in range(pos+1,len(out),6)]
        sx=sum(a[3] for a in amounts)
        sy=sum(a[4] for a in amounts)
        totals["keyless_consumptions"]+=sum(a[0]==0 for a in amounts)
        if (sx if mode else sy)>row[5] or max(sx,sy)>CAP:
            raise SystemExit("Consumption exceeds the budget")
        if mode<2 and not status and ((sx,sy)!=(x,y) or (x,y)!=(ci,co) or not cache):
            raise SystemExit("Pass totals disagree with consumed step amounts")
    return {"cases":len(rows),"groups":dict(groups),"modes":dict(modes),"pairs":dict(pairs),
            "observations":dict(totals),"validation":dict(validity)}

EXPECTED = {
  "cases": 15100,
  "cases_sha256": "c7e01352a39bb7760c30f4eaab2055a8fab44518c7551bbe7e9ce79c28e1b459",
  "control_disagreements": {
    "cached_input": 147,
    "correction": 291,
    "counter": 18,
    "dry": 968,
    "forward_done": 3374,
    "forward_limited": 1142,
    "gives_in": 2672,
    "gives_out": 272,
    "input_fee": 2784,
    "limit_in": 5202,
    "limit_out": 1043,
    "mismatch": 5381,
    "output_fee": 336,
    "reverse_done": 18,
    "reverse_limited": 270,
    "validate_input": 494,
    "validate_output": 989
  },
  "groups": {
    "arithmetic": 384,
    "budget": 108,
    "correction": 7776,
    "limits": 2656,
    "sequence": 1512,
    "sum": 1944,
    "validity": 720
  },
  "modes": {
    "forward": 6100,
    "reverse": 2540,
    "validFwd": 6460
  },
  "observations": {
    "budget_limit": 36,
    "consumptions": 24008,
    "inactive": 72,
    "keyless_consumptions": 1512,
    "skipped": 252,
    "stopped": 8515,
    "uncaught_arithmetic": 168,
    "uncaught_dry": 656,
    "with_cache": 14671,
    "with_consumption": 14206,
    "with_skips": 168
  },
  "pairs": {
    "01": 5076,
    "10": 5108,
    "11": 4916
  },
  "results_sha256": "7b25436d1b412b90e0f385b0875cab1d46d1865de4c37f02e94d98ec923fe85d",
  "validation": {
    "failed_with_output": 5381,
    "failed_zero": 789,
    "no_cache": 45,
    "success": 226,
    "uncaught_arithmetic": 64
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
         str(HERE / "PassFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("pass"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("reverse_limited","return !inLimited;","return true;"),
        ("forward_limited","processMore = !inLimited;","processMore = true;"),
        ("forward_done","return processMore || offer.fullyConsumed();","return processMore;"),
        ("reverse_done","return offer.fullyConsumed();","return false;"),
        ("input_fee","mulRatio(stpAmt.in, QUALITY_ONE, transferRateIn, /*roundUp*/ false)",
         "mulRatio(stpAmt.in, QUALITY_ONE, transferRateIn, true)"),
        ("output_fee","mulRatio(ofrAmt.in, transferRateIn, QUALITY_ONE, /*roundUp*/ true)",
         "mulRatio(ofrAmt.in, transferRateIn, QUALITY_ONE, false)"),
        ("gives_in","QUALITY_ONE,\n        /*roundUp*/ std::is_same_v<TOut, MPTAmount>",
         "QUALITY_ONE, false"),
        ("gives_out","QUALITY_ONE,\n            /*roundUp*/ std::is_same_v<TOut, MPTAmount>",
         "QUALITY_ONE, false"),
        ("limit_in","offer.limitIn(ofrAmt, inLmt, /* roundUp */ false)",
         "offer.limitIn(ofrAmt,inLmt,true)"),
        ("limit_out","stpAmt.out,\n            /*roundUp*/ true);","stpAmt.out,false);"),
        ("correction","if (stpAdjAmtRev.in == remainingIn)","if (false)"),
        ("cached_input","resultAdj.in <= cache_->in","resultAdj.in < cache_->in"),
        ("validate_input","checkNear(savCache.in, cache_->in)","true"),
        ("validate_output","checkNear(savCache.out, cache_->out)","true"),
        ("mismatch","return {false, EitherAmount(cache_->out)};",
         "return {false, EitherAmount(TOut(beast::kZero))};"),
        ("dry","Throw<FlowException>(tecPATH_DRY);","Throw<std::overflow_error>(\"dry\");"),
        ("counter","kMaxOffersToConsume{1000}","kMaxOffersToConsume{1001}")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-pass-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



