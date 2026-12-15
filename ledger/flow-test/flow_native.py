"""Offline multi-strand flow comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../FlowNative.md.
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
    "arithmetic": ("include/xrpl/basics/MathUtilities.h",
        "5e5ce5e05b9faca40f4f6b54299aa37dc27c4503e1464a1ec865f74a685078f2"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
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
    parts={
        "result":cut("strand",314,351),
        "prior":cut("strand",471,502),"active":cut("strand",513,619),"flow":cut("strand",642,971),
        "step":cut("steps",41,41)+cut("steps",511,525),
        "add":cut("arithmetic",16,25),
        "relative":cut("distance",132,142),"compare":cut("quality",237,265),
        "ter":cut("ter",22,383),
    }
    adapter = (HERE / "flow.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["finish","arbitration","retries","cleanup","quality","budget","sums"]
CAP=2**63-1
def cases():
    rows=set()
    bits=[0,1]
    def slot(upper=90,status=2,pay=4,get=5,price=90,used=1,inactive=0,key=0,clip=0):
        return (upper,status,pay,get,price,used,inactive,key,clip)
    def add(group,offers,kind=1,flags=7,mode=0,target=12,cap=18,partial=1,limit=0):
        assert 0<=target<=CAP
        typ=0 if cap is None else (2 if cap<0 else 1)
        if mode and not partial and (not flags%2 or mode==2):
            assert typ==1
        row=(group,kind,flags,mode,target,typ,cap if typ==1 else 0,partial,limit,len(offers))
        for o in offers: row+=o
        rows.add(row)
    # Payment, buy and sell completion, distinguishing absent, negative and
    # zero send limits. Keep the release's required remainingIn invariant.
    for kind,flags,mode,partial,cap,target,n in itertools.product(
            range(4),[0,1],range(3),bits,[None,-1,0,3,4,5,8,9],[0,4,5,6,10,12],range(3)):
        if mode and not partial and (not flags%2 or mode==2) and cap in [None,-1]:
            continue
        add(0,[slot(inactive=1)]*n,kind,flags,mode,target,cap,partial)
    # Failing, equal, better and worse bounds and post-execution prices.
    for first,second,mode,limit,status,price,inactive in itertools.product(
            [0,80,90,100,110],[0,90,100],range(3),[0,100],[0,1,2,4],[90,100,101],bits):
        add(1,[slot(first,status,price=price,inactive=inactive),slot(second,pay=2,get=4,inactive=1)],
            mode=mode,limit=limit)
    # A failed strand with removals can force another ranking pass. Vary
    # the budget already spent, the suffix, amendments and initial activity.
    for flags,prior,used,inactive,key,upper in itertools.product(
            [1,3],[0,1,1498,1499,1500],[1,2,749,750,1499,1500,1501],bits,[0,4],[79,90,110]):
        candidates=[slot(upper,3,used=used,inactive=inactive,key=key),slot(100,2,pay=2,inactive=1)]
        if prior:
            candidates.insert(0,slot(78,status=0,used=prior,inactive=1))
        add(2,candidates,flags=flags,limit=100)
    for flags,status,used in itertools.product([1,3],[0,1],[749,750,1499,1500,1501]):
        add(2,[slot(80,status,used=used,key=12),slot(100,2,inactive=1)],flags=flags)
    # Overlapping identifiers, expiration, absent rows and each authorization
    # side. Initial cleanup happens before any earlier successful payment.
    for flags,key,second,mode,partial,target in itertools.product(
            [1,3],range(1,15),range(1,15),[0,2],bits,[10,11]):
        add(3,[slot(80,2,key=key,inactive=1),slot(90,2,key=second,inactive=1)],
            flags=flags,mode=mode,target=target,partial=partial)
    # A singleton strand may refine its output target. The 10^-7 distance
    # exception requires both the adjustment and a close enough price.
    for flags,mode,limit,diff,clip,upper in itertools.product(
            [3,7],range(3),[99999990,100000000,100000001],[-1,0,1,9,10,11],
            [0,1,2,11,12,13],[0,90,100000001]):
        add(4,[slot(upper,2,price=limit+diff,clip=clip,inactive=1)],
            flags=flags,mode=mode,limit=limit)
    for spent,unit,active in itertools.product([0,1,1498,1499,1500,1501],[0,1,2,500,749,750],bits):
        add(5,[slot(70,0,used=spent),slot(90,2,used=unit,inactive=active)])
    for n in [998,999,1000,1001]:
        add(5,[slot(90,2,pay=1,get=1,used=0)],cap=None,target=n)
    add(5,[slot(80,0,used=0,key=3),slot(90)],target=1)
    # Checked signed accumulation for unrestricted input. Both variants of
    # unlimited sendMax allow the final addition to exceed the signed range.
    for kind,cap,margin,tail in itertools.product(
            range(4),[None,-1,CAP],[0,1,2],[1,2,3]):
        add(6,[slot(80,2,pay=CAP-margin,inactive=1,key=2),slot(90,2,pay=tail,inactive=1,key=4)],
            kind=kind,cap=cap,target=10)
    for mode,kind,cap in itertools.product(range(3),range(4),[0,1,CAP-1,CAP]):
        add(6,[slot(80,2,pay=CAP-1,get=CAP-1,inactive=1),slot(90,2,pay=1,get=1)],
            mode=mode,kind=kind,cap=cap,target=CAP,partial=0)
    return sorted(rows)
def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the flow fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["FlowEngine"]:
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
    status=Counter()
    event=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        pairs[str(row[1])]+=1
        out=list(map(int,line.split()))
        code,x,y,view,k=out[:5]
        ids=out[5:5+k]
        rounds,used,state,n=out[5+k:9+k]
        if len(out)!=9+k+9*n or ids!=sorted(set(ids)) or n>rounds or rounds>999:
            raise SystemExit("Invalid multi-strand trace")
        if bool(view)!=(code==0) or view and view!=state:
            raise SystemExit("Inconsistent surviving sandbox")
        if code not in (0,101,128,-395):
            raise SystemExit("Unknown response")
        if not 0<=x<=CAP or not 0<=y<=row[4]:
            raise SystemExit("Quantity outside bounds")
        status[str(code)]+=1
        event["passes"]+=rounds
        event["fills"]+=n
        event["multiple_fills"]+=n>1
        event["offers_used"]+=used
        event["budget_hit"]+=used>=1500
        event["at_999_passes"]+=rounds==999
        event["with_removals"]+=k>0
        event["removal_keys"]+=k
        sx=sy=last=0
        for pos in range(9+k,len(out),9):
            serial,base,index,multi,capped,maxin,target,pay,amount=out[pos:pos+9]
            if not last<serial<=rounds or index>=row[9] or not 0<amount<=target:
                raise SystemExit("Invalid winning strand")
            if capped and (pay>maxin or maxin!=row[6]-sx):
                raise SystemExit("Exceeded remaining input")
            event["multi_fills"]+=multi
            event["adjusted_fills"]+=target!=row[4]-sy
            sx+=pay
            sy+=amount
            last=serial
        if code in (0,101) and (sx,sy)!=(x,y):
            raise SystemExit("Fill amounts disagree with returned totals")
        if code not in (0,101) and (x or y):
            raise SystemExit("Error carries a nonzero total")
    return {"cases":len(rows),"groups":dict(groups),"pairs":dict(pairs),
            "status":dict(status),"events":dict(event)}

EXPECTED = {
  "cases": 14813,
  "cases_sha256": "147c5087a712d9fc68b053c2449d7871951c3d5592ce22bbfa3994f1ee95e30a",
  "control_disagreements": {
    "active_order": 4338,
    "adjustment": 251,
    "budget_start": 4,
    "budget_stop": 98,
    "crossing_gate": 720,
    "delete": 3545,
    "dry": 2984,
    "fill_kill": 340,
    "first_cleanup": 972,
    "inactive": 6976,
    "near": 276,
    "partial": 1884,
    "prior": 608,
    "quality": 194,
    "rerank": 81,
    "sell": 1040,
    "single_limit": 500,
    "suffix": 4492,
    "timeout": 3,
    "zero_max": 1440
  },
  "events": {
    "adjusted_fills": 480,
    "at_999_passes": 4,
    "budget_hit": 617,
    "fills": 18168,
    "multi_fills": 6969,
    "multiple_fills": 4343,
    "offers_used": 1460476,
    "passes": 27392,
    "removal_keys": 14695,
    "with_removals": 3545
  },
  "groups": {
    "arbitration": 2160,
    "budget": 77,
    "cleanup": 3136,
    "finish": 6480,
    "quality": 1944,
    "retries": 860,
    "sums": 156
  },
  "pairs": {
    "0": 1659,
    "1": 9836,
    "2": 1659,
    "3": 1659
  },
  "results_sha256": "7f1458c730c8ac869132a41b6439986792ea4b57647f015305edbb8de3a4e769",
  "status": {
    "-395": 3,
    "0": 8826,
    "101": 2952,
    "128": 3032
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
         str(HERE / "FlowFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("flow"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("zero_max","*remainingIn > beast::kZero","*remainingIn >= beast::kZero"),
        ("timeout","if (curTry >= maxTries)","if (curTry > maxTries)"),
        ("active_order","std::get<Quality>(lhs) > std::get<Quality>(rhs)",
         "std::get<Quality>(lhs) < std::get<Quality>(rhs)"),
        ("single_limit","activeStrands.size() == 1 && limitQuality","false"),
        ("crossing_gate","if (!strandQ || *strandQ < *limitQuality)","if (false)"),
        ("quality","if (limitQuality && q < *limitQuality","if (limitQuality && q <= *limitQuality"),
        ("near","!withinRelativeDistance(q, *limitQuality, Number(1, -7))","true"),
        ("adjustment","!adjustedRemOut || !withinRelativeDistance","!withinRelativeDistance"),
        ("rerank","if (ammContext.multiPath() && budgetLeft","if (false && budgetLeft"),
        ("budget_start","offersConsidered < maxOffersToConsider","offersConsidered <= maxOffersToConsider"),
        ("budget_stop","offersConsidered >= maxOffersToConsider","offersConsidered > maxOffersToConsider"),
        ("suffix","activeStrands.pushRemainingCurToNext(strandIndex + 1);","(void)strandIndex;"),
        ("inactive","if (!f.inactive)","if (true)"),
        ("prior","if (!checkFunds || !isRemovalCausedByPriorPasses(baseView, sb, o, j))","if (true)"),
        ("first_cleanup","!savedOuts.empty() && fix350Enabled","fix350Enabled"),
        ("delete","offerDelete(sb, ok, j);","(void)ok;"),
        ("partial","if (!partialPayment)","if (false)"),
        ("fill_kill","fillOrKillEnabled && offerCrossing != OfferCrossing::Sell","false"),
        ("sell","!fillOrKillEnabled || offerCrossing == OfferCrossing::Sell","!fillOrKillEnabled"),
        ("dry","else if (actualOut == beast::kZero)","else if (false)")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-flow-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



