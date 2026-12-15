"""Offline MPT endpoint comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../MptCheckNative.md.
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
    "end": ("src/libxrpl/tx/paths/MPTEndpointStep.cpp",
        "38e0abec7fd913ae5b949b4b76b024783472115fa294878e6e4c64f66809f608"),
    "protocol": ("include/xrpl/protocol/Protocol.h",
        "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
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
    parts={
        "end":cut("end",37,972), "cap":cut("protocol",300,300),
        "mode":cut("steps",41,41),"near":cut("steps",561,565),
        "one":cut("quality",81,81), "ter":cut("ter",22,383)+cut("ter",685,690),
        "ratio":cut("mpt",154,189).replace("r.convert_to<MPTAmount::value_type>()",
                                            "static_cast<MPTAmount::value_type>(r)"),
    }
    adapter = (HERE / "mptcheck.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["shape","lock","policy","quality","adjust","movement","failure"]
ONE=10**9
MAX=2**63-1


def cases():
    rows=set()
    cross=itertools.product
    for (src,dst),flags,prev in cross([(11,30),(30,12),(11,12),(30,30),(0,30),(30,0)],range(512),range(4)):
        rows.add((0,0,src,dst,flags,prev,1,10,ONE,ONE))
    for (src,dst),flags,locks,seen in cross([(11,30),(30,12)],range(8),range(16),[0,64,128,256]):
        rows.add((1,0,src,dst,flags+(locks<<9)+seen,0,1,10,ONE,ONE))
    # First step, direct predecessor, book, and single-step payment.
    contexts=[(11,30,1,0),(30,12,2,1),(30,12,2,2),(11,30,3,0),(30,12,3,0)]
    for (src,dst,end,prev),extra,err,balance in cross(contexts,[0,8,24,40,4,12],range(32),[-1,0,1]):
        rows.add((2,0,src,dst,end+extra+(err<<13),prev,balance,10,ONE,ONE))
    old=[(0,0,0,0,0),(1,0,0,0,0),(1,7,5,5,0),(1,10,10,10,1),(1,MAX,MAX,MAX,1)]
    rates=[(ONE,ONE),(ONE-1,ONE+1),(1250000000,1500000000),(2**32-1,2000000000)]
    caps=[(-1,None),(0,0),(0,7),(1,1),(10,7),(MAX,None),(MAX,MAX)]
    for (src,dst,end,prev),cache,(q,r),(funds,cap),debt in cross(
            contexts+[(11,30,2,1)],old,rates,caps,range(4)):
        rows.add((3,1,src,dst,end+(debt<<18),prev,funds,cap if cap is not None else -1,q,r,*cache))
    for oldin,newin,(moved,get),d,wide in cross([0,1,10,100,1000,MAX-1],
            [0,1,2,10,11,12,100,101,102,1001,1010,1011,MAX],[(7,9),(10,8),(10,12),(1,1)],
            [0,1],[0,1]):
        rows.add((4,2,11,30,1+(wide<<22),0,MAX,MAX,ONE,ONE,1,oldin,8,8,1-d,newin,moved,get,d))
    quantities=[0,1,7,8,10,11,MAX-1,MAX]
    for (src,dst,end,prev),cache,(q,r),(funds,cap),n,op in cross(
            contexts+[(11,30,2,1)],old,rates,caps,quantities,range(3)):
        if op==1 and not cache[0]:continue
        # A non-book predecessor can redeem on either pass. Alternate the cache comparison.
        flags=end+8+(3<<18)+((n%2)<<22)
        rows.add((5,3,src,dst,flags,prev,funds,cap if cap is not None else -1,q,r,*cache,op,n))
    for (src,dst,end,prev),cache,extra,failed,n,op in cross(
            contexts,old[1:4],[0,4],range(8),[0,7,10,MAX],range(3)):
        rows.add((6,3,src,dst,end+extra+(failed<<20),prev,10,10,ONE,ONE+1,*cache,op,n))
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the MPT endpoint fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["MptEndpoint"]:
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
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        if out[0]!=row[1]:
            raise SystemExit("Wrong result mode")
        if out[0]==0:
            checks[str(out[1])]+=1
            events["crossing_step"]+=out[2] and out[5]
        if out[0]==1:
            events["forward_debt_change"]+=out[4]!=out[7]
            events["charged"]+=out[5]>ONE or out[8]>ONE
        if out[0]==2:
            events["cache_expanded"]+=out[2]>row[12] or out[3]>row[13]
        if out[0]==3:
            op=row[-2]
            events[["reverse","forward","validate"][op]]+=1
            if op==2:events["valid"]+=out[1]
            events["send"]+=out[4]>=0
            events["send_failure"]+=out[5]==128
            events["create"]+=out[3]
            events["create_failure"]+=out[5]==121
            if out[6] and not all(0<=q<=MAX for q in out[7:10]):
                raise SystemExit("Invalid cache quantity")
    return {"cases":len(rows),"groups":dict(groups),"check":dict(checks),"events":dict(events)}


EXPECTED = {
  "cases": 42496,
  "cases_sha256": "2a70edde14ba3899b8ddfb74a9c89334a8059b4cb71c5769e29cd8e8a3c138be",
  "check": {
    "-290": 3680,
    "-291": 7800,
    "-84": 304,
    "-96": 512,
    "0": 2336,
    "128": 264,
    "134": 384,
    "135": 576,
    "145": 48,
    "146": 192,
    "192": 96
  },
  "control_disagreements": {
    "book": 480,
    "cached": 1488,
    "create": 1152,
    "debt": 1344,
    "dry": 132,
    "forward": 772,
    "line": 1182,
    "lock": 112,
    "maximum": 1560,
    "policy": 1468,
    "rate": 3588,
    "reverse": 785,
    "seen": 3512,
    "source": 512,
    "sourceAuth": 384,
    "trade": 192,
    "transfer": 48,
    "unit": 422,
    "valid": 482,
    "vault": 80
  },
  "events": {
    "cache_expanded": 288,
    "charged": 910,
    "create": 1152,
    "create_failure": 576,
    "crossing_step": 1468,
    "forward": 6336,
    "forward_debt_change": 1344,
    "reverse": 7680,
    "send": 11872,
    "send_failure": 1152,
    "valid": 1105,
    "validate": 7680
  },
  "groups": {
    "adjust": 1248,
    "failure": 2880,
    "lock": 1024,
    "movement": 18816,
    "policy": 2880,
    "quality": 3360,
    "shape": 12288
  },
  "results_sha256": "c5882d04e9538866bd39f2619f46b8b72eadde13a4073e87215c98f8c842eba4"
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
         str(HERE / "MptCheckFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("mptcheck"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("source","if (!sleSrc)","if (false)"),
        ("lock","if (!(ctx.isLast && ctx.isFirst))","if (true)"),
        ("vault","isVaultPseudoAccountFrozen(ctx.view, account, mptIssue_, 0)","false"),
        ("book","if (book->out.get<MPTIssue>() != mptIssue_)","if (false)"),
        ("seen","ctx.seenDirectAssets[1].insert(mptIssue_)","ctx.seenDirectAssets[0].insert(mptIssue_)"),
        ("sourceAuth","if (src_ != issuer)","if (false)"),
        ("trade","canTrade(ctx.view, mptIssue_)","tesSUCCESS"),
        ("transfer","canTransfer(ctx.view, mptIssue_, holder, ctx.strandDst)","tesSUCCESS"),
        ("dry","if (owed <= beast::kZero)","if (owed < beast::kZero)"),
        ("policy","if (ctx.offerCrossing != OfferCrossing::No)","if (false)"),
        ("maximum","std::int64_t const maxAmount = maxMPTAmount(*sle);",
         "std::int64_t const maxAmount = maxFlow.value();"),
        ("debt","if (dir == StrandDirection::Forward && cache_)","if (false)"),
        ("line","std::max<std::uint32_t>(prevStepQIn, srcQOut)","srcQOut"),
        ("rate","transferRate(sb, mptIssue_.getMptID()).value","QUALITY_ONE"),
        ("reverse","mulRatio(srcToDst, srcQOut, QUALITY_ONE, /*roundUp*/ true)",
         "mulRatio(srcToDst, srcQOut, QUALITY_ONE, /*roundUp*/ false)"),
        ("forward","tryMulRatio(in, QUALITY_ONE, srcQOut, /*roundUp*/ false)",
         "tryMulRatio(in, QUALITY_ONE, srcQOut, /*roundUp*/ true)"),
        ("unit","if (diff > smallDiff)","if (diff >= smallDiff)"),
        ("cached","if (fwdOut < cache_->out)","if (true)"),
        ("create","if (isLast_)","if (false)"),
        ("valid","checkNear(savCache.in, cache_->in)","true")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-mptcheck-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



