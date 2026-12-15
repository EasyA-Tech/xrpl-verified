"""Offline BookTip and OfferStream comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with std::expected, and the pinned sources.
Only temporary build products are written. See ../StreamNative.md.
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
    "tip": ("src/libxrpl/tx/paths/BookTip.cpp",
        "c4d2879faece714d75e284dcb94659593a6c5f049dc04b6f4a84b4ad015bea32"),
    "stream": ("src/libxrpl/tx/paths/OfferStream.cpp",
        "1a10a7b4a3a517fe05b2058f5f664d363bce67c115ea15935ff348cacf61a3b2"),
    "tipH": ("include/xrpl/tx/paths/BookTip.h",
        "1f1a795b24254ec5ced8ec3743f9a198e454b736321394fcf2dad8172d31465b"),
    "streamH": ("include/xrpl/tx/paths/OfferStream.h",
        "3fc8f8131e5b9a0aba0501cca81137a63461a04fabd3165545e5502efe89e63a"),
    "offerH": ("include/xrpl/tx/paths/Offer.h",
        "65d5427c80da74d56a0338109caedb97d6ffdd907dfadeea8afbeb9c2c5a9e3f"),
    "dirH": ("include/xrpl/ledger/helpers/DirectoryHelpers.h",
        "851cab074acb5f50ff309936e547d8edd2bf019a87fe5b1337871a43c14e3f6e"),
    "dir": ("src/libxrpl/ledger/helpers/DirectoryHelpers.cpp",
        "bd2561dcc6d0bff5f2f24170ab3e108855b2352867dfa74759a10eebe9a88dbd"),
    "indexes": ("src/libxrpl/protocol/Indexes.cpp",
        "dc213a97d6f168c51d4a7e14d482c1d5fb15ff3252046fc28f1ef47c0371c617"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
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
        "tip":cut("tip",13,65),"tipH":cut("tipH",19,68),
        "stream":cut("stream",45,499),"streamH":cut("streamH",40,205),
        "offerH":cut("offerH",28,81)+cut("offerH",118,127)+
            cut("offerH",177,189)+cut("offerH",250,262),
        "dir":cut("dirH",20,95)+cut("dir",18,27),
        "indexes":cut("indexes",200,218),
        "amounts":cut("quality",27,67),"less":cut("quality",237,241),
        "ter":cut("ter",22,383),"success":cut("ter",685,690),
    }
    adapter = (HERE / "stream.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["tip","budget","book","domain","lp","funds","small","priority"]
def cases():
    samples=set()
    bits=[0,1]
    kinds=[p for p in itertools.product(range(3),repeat=2) if p!=(0,0)]
    high=2**64-1
    def item(q=7,child=0,state=1,issuer=0,expiry=0,domain=0,deep=0,member=1,
             ai=1,ao=1,p=3,g=4,f=5,c=5,cp=1,cg=1,overflow=0,eff=7):
        # state 0 is a missing offer, 1 present, 2 empty directory, 3 absent directory.
        return (q,child,state,issuer,expiry,domain,deep,member,ai,ao,p,g,f,c,cp,cg,overflow,eff)
    def add(group,rows,mode=1,rules=15,kinds=(2,1),domain=0,ii=1,io=1,pi=0,po=0,
            limit=9,start=0):
        assert 0<=start<=limit and all(a[0]<=b[0] for a,b in zip(rows,rows[1:]))
        assert all(a[0]!=b[0] or (a[1]==b[1] and a[2]<2 and b[2]<2)
                   for a,b in zip(rows,rows[1:]))
        case=(group,mode,rules,*kinds,domain,ii,io,pi,po,limit,start,len(rows))
        samples.add(case+tuple(itertools.chain.from_iterable(rows)))
    # Direct BookTip calls. A missing entry persists without stream.erase.
    for flags in itertools.product(range(4),repeat=4):
        for child in bits:
            rows=[item(q,child,state) for q,state in zip([0,1,2,high],flags)]
            add(0,rows,mode=0,limit=5)
    for child in bits:
        for states in itertools.product(bits,repeat=3):
            add(0,[item(7,child,s) for s in states]+[item(9),item(high,1)],mode=0,limit=6)
    add(0,[],mode=0,limit=3)
    # Counter is shared, and raw quality is read before the counter increment.
    for limit in range(6):
        for start in range(limit+1):
            for child,first in itertools.product(bits,[0,1,2,3]):
                rows=[item(0),item(2,child,first,expiry=100),item(3,child,0),
                      item(4,child,1,deep=1),item(7,child)]
                add(1,rows,limit=limit,start=start)
    add(1,[])
    # Both gateway accounts are looked up, except for XRP.
    for pair,ii,io in itertools.product(kinds,bits,bits):
        add(2,[item()],kinds=pair,ii=ii,io=io)
    # Membership, book-domain mismatch, inclusive expiration and priority of deep freeze.
    for rules,domain,listed,member,expiry,deep in itertools.product(
            [0,2,4,6],[0,77],[0,77,78],bits,[0,99,100,101],bits):
        add(3,[item(domain=listed,member=member,expiry=expiry,deep=deep),item(9,domain=domain)],
            rules=rules,domain=domain)
    # Each side may be a non-LP, a lookup error or a pool with authorization result.
    for pair,rules,pi,po,ai,ao in itertools.product(kinds,[0,8],range(3),range(3),bits,bits):
        add(4,[item(ai=ai,ao=ao),item(9)],rules=rules,kinds=pair,pi=pi,po=po)
    # Self-issued IOU default, self-issued MPT capacity and ordinary holdings.
    for pair,issuer,f,c,(p,g) in itertools.product(kinds,bits,[10,0,1,4,5],[10,0,1,4,5],
                                                   [(0,4),(3,0),(10,4),(3,10),(3,4)]):
        if issuer and not pair[1]: continue
        add(5,[item(issuer=issuer,f=f,c=c,p=p,g=g),item(9)],kinds=pair)
    # A synthetic IOU unit is 10^-81, exactly the minimum positive IOU.
    for pair,rules,issuer,(p,g),(f,c),(cp,cg,overflow),eff in itertools.product(
            kinds,[0,1],bits,[(1,4),(3,4),(4,4)],[(1,1),(1,4),(4,4)],
            [(0,1,0),(1,0,0),(1,1,0),(2,1,0),(1,1,1)],[6,7,8]):
        if issuer and not pair[1]: continue
        add(6,[item(issuer=issuer,p=p,g=g,f=f,c=c,cp=cp,cg=cg,overflow=overflow,eff=eff),
               item(9)],rules=rules,kinds=pair)
    # Independent skip reasons at the same directory, then a worse quality.
    skip=[item(state=0),item(expiry=100),item(deep=1),item(f=0,c=0),
          item(f=0,c=2),item(f=1,c=1,cp=0),item()]
    for a,b,c in itertools.product(skip,repeat=3):
        add(7,[a,b,c,item(11,1)],limit=4)
    return sorted(samples)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the stream fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["BookTip","Stream"]:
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
    status=Counter()
    raw=Counter()
    counters=Counter()
    chosen=Counter()
    assigned=stopped=different=permanent=consumed=removed=0
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        vals=list(map(int,line.split()))
        mode=row[1]
        if vals[0]!=mode:
            raise SystemExit("Bad mode")
        pos=1
        def take(width=1):
            nonlocal pos
            total=vals[pos]*width
            r=vals[pos+1:pos+total+1]
            pos+=1+total
            return r
        if not mode:
            for _ in range(row[10]):
                hit,high,low,index,entry,q=vals[pos:pos+6]
                pos+=6
                dropped=take()
                tried=take()
                raw["calls"]+=1
                raw["deleted"]+=len(dropped)
                raw["roots"]+=len(tried)
                if hit:
                    raw["found"]+=1
                    raw["missing"]+=not entry
                    raw["child"]+=high==4
                    if not q or q!=low or high not in [1,4] or q!=tried[-1]:
                        raise SystemExit("Bad book-tip selection")
        else:
            code,count,first=vals[1:4]
            pos=4
            status[str(code)]+=1
            assigned+=first!=0
            counters[str(count)]+=1
            if not row[11]<=count<=row[10]:
                raise SystemExit("Step budget exceeded")
            if first and not code and count==row[11]:
                stopped+=1
            if code==1:
                key,q,owner,p,g,funds=vals[pos:pos+6]
                pos+=6
                if not first or q<first or min(p,g,funds)<=0:
                    raise SystemExit("Unexpected selected offer")
                different+=q!=first
                chosen[str(row[3])+str(row[4])]+=1
            flagged=take()
            deleted=take()
            main=take(3)
            cancel=take(3)
            if flagged!=sorted(set(flagged)) or main!=cancel:
                raise SystemExit("Invalid permanent set or missing-entry update")
            permanent+=len(flagged)
            consumed+=len(deleted)
            removed+=len(main)//3
        if pos!=len(vals):
            raise SystemExit("Bad result framing")
    return {"cases":len(rows),"groups":dict(groups),"direct_tip":dict(raw),
            "status":dict(status),"counter":dict(counters),"raw_assigned":assigned,
            "raw_before_budget_stop":stopped,"different_selected_quality":different,
            "selected_pairs":dict(chosen),"flagged_permanent":permanent,
            "consumed_existing":consumed,"missing_updates_each_view":removed}

EXPECTED = {
  "cases": 7563,
  "cases_sha256": "2b5cd4cf73c3e931aa7c7726500ba891eb9e7515fccdeec1148840ff26ce26d2",
  "consumed_existing": 3666,
  "control_disagreements": {
    "cancel_update": 219,
    "counter": 132,
    "domain": 16,
    "expiry": 177,
    "lp": 99,
    "membership": 8,
    "overflow": 138,
    "raw": 3205,
    "repeat": 758,
    "self_iou": 795,
    "unchanged": 519,
    "worse_quality": 524
  },
  "counter": {
    "0": 29,
    "1": 3698,
    "2": 2935,
    "3": 76,
    "4": 260,
    "5": 36
  },
  "different_selected_quality": 3053,
  "direct_tip": {
    "calls": 2659,
    "child": 895,
    "deleted": 314,
    "found": 1790,
    "missing": 1476,
    "roots": 2684
  },
  "flagged_permanent": 3129,
  "groups": {
    "book": 32,
    "budget": 169,
    "domain": 384,
    "funds": 1750,
    "lp": 576,
    "priority": 343,
    "small": 3780,
    "tip": 529
  },
  "missing_updates_each_view": 257,
  "raw_assigned": 7013,
  "raw_before_budget_stop": 48,
  "results_sha256": "f03bdcccd2ac1b57a447751412f0c5c307d1f63343891c5636ec5779f3b8c19c",
  "selected_pairs": {
    "01": 834,
    "02": 828,
    "10": 457,
    "11": 831,
    "12": 851,
    "20": 451,
    "21": 1580,
    "22": 827
  },
  "status": {
    "-1": 138,
    "0": 221,
    "1": 6659,
    "144": 16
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
         str(HERE / "StreamFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("stream"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("repeat","--book_;","(void)book_;"),
        ("counter","if (count_ >= limit_)","if (count_ > limit_)"),
        ("raw","if (!rawTipQuality_)","if (true)"),
        ("cancel_update","erase(cancelView_);","(void)cancelView_;"),
        ("expiry","sfExpiration]}} <= expire_","sfExpiration]}} < expire_"),
        ("lp","(!lpTokenAuthorized(lpTokenIn_) || !lpTokenAuthorized(lpTokenOut_))","false"),
        ("domain","if (view_.rules().enabled(fixCleanup3_4_0) && book_.domain.has_value()",
         "if (false && book_.domain.has_value()"),
        ("membership","!view_.rules().enabled(fixCleanup3_3_0) || book_.domain.has_value()","true"),
        ("self_iou","return amtDefault;","return T{};"),
        ("unchanged","return ownerFunds_ ==","return true || ownerFunds_ =="),
        ("worse_quality","return lhs.value_ > rhs.value_;","return lhs.value_ < rhs.value_;"),
        ("overflow","if (view_.rules().enabled(featureMPTokensV2))","if (false)")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-stream-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



