"""Offline OfferCreate flowCross comparison with Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler and the pinned sources.
Only temporary build products are written. See ../CrossingNative.md.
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
    "create": ("src/libxrpl/tx/transactors/dex/OfferCreate.cpp",
        "90a7466883dd6e2182e22aae08e99e7838e0ddb8ac8456d3e945e2373cb96ac7"),
    "flags": ("include/xrpl/protocol/TxFlags.h",
        "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
    "limits": ("include/xrpl/protocol/Protocol.h",
        "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
    "amount": ("include/xrpl/protocol/STAmount.h",
        "2547d0a51cec07ece5b3f8a43e916677b8d7f31d3a8c94c7c8d90184ea4f880f"),
    "round": ("src/libxrpl/protocol/Quality.cpp",
        "50084253886010b09e65fdb992707d95d89329e9ce7c9a019af04f4010c706d1"),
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
    def src(name):
        return raw[name].decode()
    constants=""
    for name in ["tfPassive","tfSell","tfFillOrKill"]:
        value,=re.findall(r"TF_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",src("flags"))
        constants+=f"constexpr U32 {name}={value};\n"
    parts={
        "constants":constants,"parity":cut("quality",81,81),
        "increment":cut("round",25,31),"maxToken":cut("limits",300,300),
        "limits":cut("amount",62,62)+cut("amount",65,65)+cut("amount",67,69),
        "clear":cut("amount",592,600),"cross":cut("create",399,668),
        "ter":cut("ter",22,383),"success":cut("ter",685,690),
    }
    adapter = (HERE / "crossing.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["policy","funding","threshold","residual","stale","exceptions"]

def cases():
    rows=set()
    one=10**9
    adjusted=1250000000
    q=(85<<56)+2*10**15
    g=(85<<56)+25*10**14
    passive,fok,sell=1<<16,1<<18,1<<19
    bits=[0,1]
    def add(group,rules=3,flags=0,domain=0,ik=1,ok=3,start=300,finish=250,rate=adjusted,
            own=q,gross=250,overflow=0,raised=g,fee=g+1,composition=0,code=0,
            actual_in=42,actual_out=20,net=34,fail=0,stale=()):
        assert len(stale)%2==0
        rows.add((group,rules,flags,domain,ik,ok,start,finish,rate,own,gross,
                  overflow,raised,fee,composition,code,actual_in,actual_out,
                  net,fail,len(stale)//2,*stale))
    # Kinds are XRP, other IOU, self-issued IOU, other MPT and self-issued MPT.
    for rules,b,domain,(ik,ok) in itertools.product(
            range(4),range(8),[0,77],itertools.permutations(range(5),2)):
        flags=(passive if b&1 else 0)|(fok if b&2 else 0)|(sell if b&4 else 0)
        add(0,rules,flags,domain,ik,ok)
    # 999 represents a projected negative balance of one unit.
    for ik,start,finish,flags,rate in itertools.product(
            range(5),[999,0,1,199,200,201,249,250,251],[999,0,1,200],[0,sell],[one,adjusted]):
        add(1,flags=flags,ik=ik,ok=(ik+1)%5,start=start,finish=finish,rate=rate)
    # Gross amount overflow and composed-quality overflow are independent observations.
    for rules,ik,flags,own,raised,overflow,composition,start in itertools.product(
            range(4),[1,3],[0,passive],[0,q],[0,g],bits,bits,[199,251]):
        add(2,rules,flags,ik=ik,ok=2,own=own,raised=raised,overflow=overflow,
            composition=composition,start=start)
    # Exercise actual amount, net charge, equality at zero and clamp boundaries.
    for (ik,ok),flags,rate,code,(ai,ao,net) in itertools.product(
            itertools.permutations(range(5),2),[0,sell],[one,adjusted],[0,105,128],
            [(0,0,0),(1,1,1),(42,20,34),(199,99,160),(200,100,160),
             (201,100,161),(249,99,200),(250,100,200),(251,101,201)]):
        add(3,flags=flags,ik=ik,ok=ok,rate=rate,code=code,
            actual_in=ai,actual_out=ao,net=net,stale=(1,0,0,1))
    # Two entries cover every ordered mixture of absence, success, error,
    # thrown peek and thrown deletion in both sandboxes. Three cover ordinary outcomes.
    for code,outcomes in itertools.product([0,128],itertools.product(range(5),repeat=4)):
        add(4,code=code,stale=outcomes)
    for outcomes in itertools.product(range(3),repeat=6):
        add(4,stale=outcomes)
    # Inject a failure at one helper observation. Unreached failures have no effect.
    for ik,flags,overflow,fail,code in itertools.product(
            range(5),[0,sell],bits,range(1,12),[0,128]):
        add(5,flags=flags,ik=ik,ok=(ik+1)%5,overflow=overflow,code=code,
            fail=fail,stale=(1,1,2,1))
    return sorted(rows)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the crossing fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["Crossing"]:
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
    codes=Counter()
    residual=Counter()
    requests=Counter()
    attempts=[Counter(),Counter()]
    removals=[0,0]
    different=no_request=engine_errors=wrapped=0
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        vals=list(map(int,line.split()))
        rc,ik,vi,ni,ei,ok,vo,no,eo,called=vals[:10]
        codes[str(rc)]+=1
        if (ik,ok)!=row[4:6] or ni or no:
            raise SystemExit("Invalid amount or reversed crossing assets")
        if (vi,vo)==(200,100):
            residual["unchanged"]+=1
        elif vi==0 and vo==0:
            residual["empty"]+=1
        else:
            residual["other"]+=1
        pos=10
        if called:
            d,delivery,dn,de,src,dst,via,default,partial,owner,sell,q,t,send,sn,se,dom=vals[pos:pos+17]
            pos+=17
            if (d,t,src,dst,default,owner,dom)!=(ok,ik,10,10,1,1,row[3]):
                raise SystemExit("Invalid flow request coordinates")
            if via!=int(ik!=0 and ok!=0) or partial!=int(not row[2]&(1<<18)):
                raise SystemExit("Wrong path or fill-or-kill policy")
            requests["sell" if sell else "buy"]+=1
            requests["with_xrp" if via else "direct_only"]+=1
            wrapped+=q==2**64-1
            engine_errors+=row[15]!=0 and row[19]!=6
        else:
            no_request+=1
        n=vals[pos]
        targets=vals[pos+1:pos+1+n]
        pos+=1+n
        if targets!=([11+2*i for i in range(row[20])] if called and row[19]!=6 else []):
            raise SystemExit("Unexpected stale-offer targets")
        count=vals[pos]
        pos+=1
        success=[[],[]]
        for _ in range(count):
            index,main,status=vals[pos:pos+3]
            pos+=3
            if index not in targets:
                raise SystemExit("Unexpected stale-offer removal")
            i=1-main
            attempts[i][str(status)]+=1
            if not status:
                success[i].append(index)
        for i in range(2):
            n=vals[pos]
            if vals[pos+1:pos+1+n]!=success[i]:
                raise SystemExit("Wrong successful removals")
            pos+=1+n
            removals[i]+=n
        if pos!=len(vals):
            raise SystemExit("Unexpected result length")
        different+=success[0]!=success[1]
    return {"cases":len(rows),"groups":dict(groups),"status":dict(codes),
            "residual":dict(residual),"flow_requests":dict(requests),"no_request":no_request,
            "non_success_replies":engine_errors,"passive_wrap":wrapped,
            "primary_attempts":dict(attempts[0]),"cancel_attempts":dict(attempts[1]),
            "primary_success":removals[0],"cancel_success":removals[1],
            "different_drop_lists":different}

EXPECTED = {
  "cancel_attempts": {
    "-195": 933,
    "0": 3733,
    "999": 204
  },
  "cancel_success": 3733,
  "cases": 7091,
  "cases_sha256": "e9d5702b536ca0b3a7ad8b1d659e2f9de241086e3a85effd0f31262e7171080d",
  "control_disagreements": {
    "balance_cap": 368,
    "buy_remainder": 2398,
    "cancel_sweep": 3686,
    "iou_overflow": 92,
    "issuer": 32,
    "mpt_overflow": 92,
    "partial": 640,
    "passive": 776,
    "reply_status": 1681,
    "sell_fee": 326,
    "sell_limit": 870,
    "success_only": 2224,
    "via_xrp": 4963
  },
  "different_drop_lists": 3444,
  "flow_requests": {
    "buy": 4559,
    "direct_only": 1792,
    "sell": 2196,
    "with_xrp": 4963
  },
  "groups": {
    "exceptions": 440,
    "funding": 720,
    "policy": 1280,
    "residual": 2160,
    "stale": 1979,
    "threshold": 512
  },
  "no_request": 336,
  "non_success_replies": 2225,
  "passive_wrap": 40,
  "primary_attempts": {
    "-195": 1389,
    "0": 3549,
    "999": 340
  },
  "primary_success": 3549,
  "residual": {
    "empty": 568,
    "other": 3234,
    "unchanged": 3289
  },
  "results_sha256": "c055eea606f2eb7e8c9f17d73bb5e7884373c18ad4355f28773d01eea427c8aa",
  "status": {
    "0": 5563,
    "103": 128,
    "144": 1400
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
         str(HERE / "CrossingFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("crossing"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("issuer","if (disallowUnfunded && inStartBalance <= beast::kZero)",
         "if (inStartBalance <= beast::kZero)"),
        ("mpt_overflow","if (!psb.rules().enabled(featureMPTokensV2))","if (true)"),
        ("iou_overflow","if (!psb.rules().enabled(fixCleanup3_5_0))","if (true)"),
        ("passive","++threshold;","(void)threshold;"),
        ("balance_cap","if (sendMax > inStartBalance)","if (false)"),
        ("via_xrp","if (!takerAmount.in.native() && !takerAmount.out.native())","if (false)"),
        ("partial","!ctx_.tx.isFlag(tfFillOrKill)","true"),
        ("sell_limit","kMaxMpTokenAmount / 2","kMaxMpTokenAmount"),
        ("cancel_sweep","offerDelete(psbCancel, otr, j_);","(void)otr;"),
        ("success_only","for (auto const& toRemove : result.removableOffers)",
         "if (isTesSuccess(result.result())) for (auto const& toRemove : result.removableOffers)"),
        ("sell_fee","afterCross.in -= nonGatewayAmountIn;","afterCross.in -= result.actualAmountIn;"),
        ("buy_remainder","afterCross.out -= result.actualAmountOut;","(void)afterCross.out;"),
        ("reply_status","return {tesSUCCESS, afterCross};","return {result.result(), afterCross};")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-crossing-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



