"""Offline BookStep comparison with Lean 4.19.0.

Requires Python 3.10+, C++23 with __int128, and the pinned sources.
Only temporary build products are written. See ../BookStepNative.md.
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
    "offer": ("include/xrpl/tx/paths/Offer.h",
        "65d5427c80da74d56a0338109caedb97d6ffdd907dfadeea8afbeb9c2c5a9e3f"),
    "amm": ("include/xrpl/tx/paths/AMMOffer.h",
        "e2e204c1e40dfc676a96748f4cb3ef349e5ff37f280770758039c919cf74b495"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
    "stream": ("include/xrpl/tx/paths/OfferStream.h",
        "3fc8f8131e5b9a0aba0501cca81137a63461a04fabd3165545e5502efe89e63a"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "asset": ("include/xrpl/protocol/Asset.h",
        "01d9586da2e977e63127b1f69087934479dc276d232dfac8f88cc2f188a66638"),
    "issue": ("include/xrpl/protocol/Issue.h",
        "2f9ca987af52f6cabd23de114ccb37bfd469bce471c9549a1789cffb76f4b040"),
    "issueCpp": ("src/libxrpl/protocol/Issue.cpp",
        "78f4b4eab9ec377fe25f48ed4b931cf4ad559cf2f4faccea59ccaee842658b59"),
    "ledger": ("include/xrpl/protocol/LedgerFormats.h",
        "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "parity": ("src/libxrpl/protocol/Rate2.cpp",
        "8afbb3a0b637cfc6e52d7cd03a15693ea5fd6b9904673d669acb31d438538af5"),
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
    constants=""
    for name in ["lsfHighNoRipple","lsfLowNoRipple"]:
        value,=re.findall(r"LSF_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",raw["ledger"].decode())
        constants+=f"constexpr U32 {name}={value};\n"
    ratio=cut("mpt",154,189).replace("r.convert_to<MPTAmount::value_type>()",
                                      "static_cast<MPTAmount::value_type>(r)")
    parts={
        "fields":cut("book",59,93),"ctor":cut("book",108,136),
        "method":cut("book",244,250),"derived":cut("book",320,590),
        "each":cut("book",693,741)+cut("book",771,1105),
        "checks":cut("book",1644,1803),
        "debt":cut("book",161,165),"selection":cut("book",274,301),
        "bound":cut("book",603,682)+cut("book",1193,1280),
        "clob":cut("offer",139,151),"pool":cut("amm",124,136),
        "counter":cut("stream",44,72),
        "amounts":cut("quality",27,67),"compare":cut("quality",237,265),
        "one":cut("quality",81,81),"parity":cut("parity",12,12),"ratio":ratio,
        "issueEq":cut("issue",78,82),"assetEq":cut("asset",229,245),
        "consistent":cut("issueCpp",65,69)+cut("asset",322,328),
        "ledger":constants,"ter":cut("ter",22,383),"success":cut("ter",685,690),
    }
    adapter = (HERE / "bookstep.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["shape","path","policy","trading","ranking","progress","capacity","fees","authorization","callbacks","quality"]
def cases():
    samples=set()
    bits=[0,1]
    pairs=[(0,1),(0,3),(1,0),(1,2),(1,3),(3,0),(3,1),(3,4)]
    cap=2**63-1
    def check(group,ik,ok,src=10,prev=0,first=0,v2=1,ii=1,io=1,line=1,ti=0,to=0,seen=0):
        samples.add((group,0,ik,ok,src,prev,first,v2,ii,io,line,ti,to,seen))
    for ik,ok,first,v2 in itertools.product(range(8),range(8),bits,bits):
        check(0,ik,ok,13,first=first,v2=v2)
    for (ik,ok),seen,ii,io in itertools.product(pairs,range(16),bits,bits):
        check(1,ik,ok,13,first=1,seen=seen,ii=ii,io=io)
    for (ik,ok),prev,line,ti,to in itertools.product(
            pairs,[0,1,2,9,21],range(5),[0,139],[0,192]):
        check(1,ik,ok,prev=prev,line=line,ti=ti,to=to)
    def offer(owner=21,q=100,x=200,y=100,funds=200,same=1,auth=1,cancel=1,
              send_in=1,send_out=1,action=1):
        return (owner,q,x,y,funds,same,auth,cancel,send_in,send_out,action)
    def add(group,cross=1,default=1,limit=100,src=10,dst=20,amm=0,multi=0,prev=0,
            pair=(1,3),deliver=None,domain=0,redeem=1,pays=1,ri=1250000000,ro=1500000000,
            maximum=0,available=500,ti=0,to=0,rules=3,pool=None,offers=(),raw=None,
            removed=(),counts=(),single=None):
        ik,ok=pair
        if deliver is None: deliver=ok
        mode=1 if single is not None else 2
        row=(group,mode,rules,cross,default,limit,src,dst,amm,multi,prev,ik,ok,deliver,
             domain,redeem,pays,ri,ro,maximum,available,ti,to)
        if mode==1:
            samples.add(row+single)
            return
        if raw is None:
            raw=offers[0][1] if offers and offers[0] else 0
        if pool is not None:
            assert amm
            row+=(1,*pool)
        else:
            row+=(0,)
        row+=(len(offers),)
        for i,o in enumerate(offers):
            count=counts[i] if counts else (i+1 if o else i)
            drop=removed[i] if removed else 0
            row+=(raw,drop,count)
            if o is not None:
                row+=(81-i,*o)
            else:
                row+=(0,)
        samples.add(row)
    # Directly exercise both policy classes without invoking the stream.
    for crossing,default,multi,amm,pool,q,owner,prev in itertools.product(
            bits,bits,bits,bits,bits,[99,100,101],[10,21],[0,1,10]):
        add(2,crossing,default,dst=10,amm=amm,multi=multi,prev=prev,
            single=(pool,*offer(owner=owner,q=q)))
    for pair,prev,owner,dst,deliver,a,b in itertools.product(
            pairs,[0,1,2,10],[11,13,14,21],[11,13,14],[0,3],bits,bits):
        add(3,prev=prev,pair=pair,dst=dst,deliver=deliver,
            single=(0,*offer(owner=owner,send_in=a,send_out=b)))
    for pair,ti,to in itertools.product(pairs,[0,139],[0,192]):
        add(3,pair=pair,ti=ti,to=to,single=(0,*offer()))
    # Raw quality may predate a stream removal. Include all-empty and AMM-only streams.
    for rules,cross,multi,domain,liquidity,raw,drop,found in itertools.product(
            range(4),bits,bits,[0,77],range(5),[90,100],[0,34],bits):
        add(4,cross,limit=95,multi=multi,rules=rules,domain=domain,amm=int(bool(liquidity)),raw=raw,
            offers=[offer() if found else None],removed=[drop],counts=[3],
            pool=None if liquidity<2 else offer(owner=30,q=[0,0,88,100,110][liquidity]))
    # Attempted versus unattempted, same versus worse quality, callback stop/continue.
    for rules,cross,default,multi,action,q1,q2 in itertools.product(
            range(4),bits,bits,bits,range(3),[99,100],[100,101]):
        for first in [offer(owner=10,q=q1),offer(auth=0,cancel=0,q=q1),offer(q=q1,action=action)]:
            add(5,cross,default,limit=101,dst=10,multi=multi,rules=rules,
                offers=[first,offer(q=q2,action=action),offer(q=q2)],counts=[1,4,1000])
    # First MPT book uses issuer availability. Later books use MaximumAmount.
    for pair,prev,owner,available,limit,redeem in itertools.product(
            [(3,0),(3,1),(3,4)],[0,1,10],[13,21],[0,1,199,249,250,251],[0,1,199,200,201],bits):
        add(6,pair=pair,prev=prev,maximum=limit,available=available,redeem=redeem,
            offers=[offer(owner=owner)])
    # Fee clipping and recomputation at one-unit, rounding and maximum boundaries.
    for pair,rules,same,funds,pays in itertools.product(
            pairs,range(4),bits,[0,1,2,3,99,100,149,150],bits):
        add(7,pair=pair,rules=rules,pays=pays,
            offers=[offer(x=99,y=100,funds=funds,same=same),offer(q=101)])
    for rules,prev,owner,x,y in itertools.product(range(4),[0,1],[13,14,21],
            [cap*4//5,cap*4//5+1,cap],[100,cap]):
        add(7,rules=rules,prev=prev,pair=(3,4),maximum=200,
            offers=[offer(owner=owner,x=x,y=y)])
    for rules,y,ro,funds in itertools.product(range(4),[1,3,99,101],[1250000000,1500000000],[1,2,200]):
        add(7,rules=rules,pair=(1,3),ro=ro,offers=[offer(y=y,funds=funds)])
    # Current versus cancellation authorization, trade and transfer restrictions.
    for rules,cross,pair,previous,auth,cancel,send_in,send_out in itertools.product(
            range(4),bits,pairs,[0,1,10],bits,bits,bits,bits):
        add(8,cross,rules=rules,pair=pair,prev=previous,
            offers=[offer(auth=auth,cancel=cancel,send_in=send_in,send_out=send_out),offer()])
    for ti,to in itertools.product([0,139],[0,192]):
        add(8,ti=ti,to=to,offers=[offer()])
    for rules,multi,cross,owner,action,prev in itertools.product(
            range(4),bits,bits,[10,11,13,21],range(3),[0,1,10]):
        add(9,cross,dst=10,prev=prev,multi=multi,rules=rules,limit=101,
            offers=[offer(owner=owner,action=action),offer(),offer(q=101)])
        add(9,cross,dst=10,prev=prev,multi=multi,rules=rules,limit=101,
            amm=1,pool=offer(owner=30,action=action),offers=[offer(),offer(q=101)])
    # AMM threshold and pricing, fee adjustment, curve composition and exceptions.
    def rank(rules,cross,multi,domain,amm,lob,pool,behavior,redeem=1,pays=1,
             ik=1,ok=3,dst=20,deliver=3):
        samples.add((10,3,rules,cross,1,100,10,dst,amm,multi,0,ik,ok,deliver,domain,
                     redeem,pays,1250000000,1500000000,0,500,0,0,lob,pool,behavior))
    for rules,cross,multi,domain,amm,lob,pool in itertools.product(
            [0,4],bits,bits,[0,77],bits,[0,90,100,110],[0,90,100,110]):
        rank(rules,cross,multi,domain,amm,lob,pool,0)
    for rules,cross,multi,(lob,pool),redeem,pays,behavior in itertools.product(
            [0,2],bits,bits,[(0,0),(100,0),(100,90),(90,100),(100,100)],bits,bits,range(6)):
        rank(rules,cross,multi,0,1,lob,pool,behavior,redeem,pays)
    for cross,multi,(lob,pool),(ik,ok),dst,deliver in itertools.product(
            bits,bits,[(0,100),(100,0)],pairs,[13,14],[0,3,4]):
        rank(7,cross,multi,0,1,lob,pool,0,1,1,ik,ok,dst,deliver)
    return sorted(samples)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the book-step fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["StepPolicyCheck","BookStep","StepPolicyQuality"]:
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
    check=Counter()
    policy=Counter()
    run=Counter()
    totals=Counter()
    pairs=Counter()
    quality=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        mode=row[1]
        if not out or out[0]!=mode:
            raise SystemExit("Unexpected mode")
        if mode==0:
            check[str(out[1])]+=1
            if len(out)!=6:
                raise SystemExit("Wrong check result")
        elif mode==1:
            _,self_cross,eligible,target,q,ri,ro,issuer_in,issuer_out,dex=out
            policy["self_cross"]+=self_cross
            policy["passes_quality"]+=eligible
            policy["query_without_limit"]+=1-target
            policy["passes_dex"]+=dex
        elif mode==3:
            _,asked,has,target,chosen,q,b_kind,bound,dd,f_kind,func,fd=out
            quality["amm_requests"]+=asked
            quality["with_threshold"]+=has
            quality["selected_amm"]+=chosen==2
            quality["selected_lob"]+=chosen==1
            quality["returned_bound"]+=b_kind==1
            quality["overflow_filtered"]+=chosen!=0 and b_kind==0
            quality["propagated_overflow"]+=b_kind==3
            quality["propagated_exception"]+=b_kind==4
            quality["returned_curve"]+=f_kind==2
            quality["function_overflow"]+=f_kind==3
        else:
            _,overflow,counter,n=out[:4]
            dropped=out[4:4+n]
            if dropped!=sorted(set(dropped)) or counter>1000:
                raise SystemExit("Invalid permanent set or step count")
            pos=4+n
            asked=out[pos]
            pos+=1
            if asked not in [0,1] or bool(asked)!=bool(not row[14]):
                raise SystemExit("Unexpected AMM query")
            if asked:
                run["queries_without_limit"]+=1-out[pos]
                pos+=2
            calls=out[pos]
            pos+=1
            run["payment" if not row[3] else "offer_crossing"]+=1
            run["counter_limit"]+=counter==1000
            run["propagated_overflow"]+=overflow
            run["with_callbacks"]+=calls>0
            run["with_removals"]+=n>0
            run["amm_queries"]+=asked
            totals["permanent"]+=n
            totals["callbacks"]+=calls
            pairs[str(row[11])+str(row[12])]+=1
            for _ in range(calls):
                key,x,y,step_in,step_out,gives,ri,ro,limited=out[pos:pos+9]
                if min(x,y,step_in,step_out,gives)<0 or min(ri,ro)<10**9:
                    raise SystemExit("Invalid callback arguments")
                totals["amm_callbacks"]+=key==0
                totals["input_limited"]+=limited
                pos+=9
            if pos!=len(out):
                raise SystemExit("Unexpected callback trace")
    return {"cases":len(rows),"groups":dict(groups),"check_status":dict(check),
            "policy_observations":dict(policy),"iterations":dict(run),
            "iterator_pairs":dict(pairs),"events":dict(totals),"quality":dict(quality)}

EXPECTED = {
  "cases": 15656,
  "cases_sha256": "fa0e977b27144a03d6ce5ebd3b8a36d25c21c62a9fea60387c7d7a9b75a73bf7",
  "check_status": {
    "-290": 448,
    "-291": 136,
    "-90": 80,
    "-94": 40,
    "0": 314,
    "133": 40,
    "139": 340,
    "192": 170
  },
  "control_disagreements": {
    "auth_view": 584,
    "callback": 117,
    "cap": 168,
    "curve": 174,
    "deliver": 490,
    "loop": 64,
    "mpt_round": 48,
    "no_ripple": 80,
    "quality_change": 816,
    "quality_domain": 64,
    "quality_overflow": 36,
    "ranked": 90,
    "self": 216,
    "stale": 30,
    "threshold": 7075,
    "tie": 224,
    "transfer": 176,
    "waiver": 132,
    "zero_clip": 76
  },
  "events": {
    "amm_callbacks": 400,
    "callbacks": 9324,
    "input_limited": 251,
    "permanent": 3480
  },
  "groups": {
    "authorization": 3076,
    "callbacks": 720,
    "capacity": 1080,
    "fees": 1264,
    "path": 1312,
    "policy": 576,
    "progress": 1152,
    "quality": 1836,
    "ranking": 1280,
    "shape": 256,
    "trading": 3104
  },
  "iterations": {
    "amm_queries": 7932,
    "counter_limit": 279,
    "offer_crossing": 5460,
    "payment": 3112,
    "propagated_overflow": 265,
    "queries_without_limit": 344,
    "with_callbacks": 7403,
    "with_removals": 3399
  },
  "iterator_pairs": {
    "01": 512,
    "03": 512,
    "10": 512,
    "12": 512,
    "13": 3764,
    "30": 872,
    "31": 872,
    "34": 1016
  },
  "policy_observations": {
    "passes_dex": 3080,
    "passes_quality": 3632,
    "query_without_limit": 24,
    "self_cross": 48
  },
  "quality": {
    "amm_requests": 1516,
    "function_overflow": 188,
    "overflow_filtered": 36,
    "propagated_exception": 72,
    "propagated_overflow": 36,
    "returned_bound": 1412,
    "returned_curve": 348,
    "selected_amm": 452,
    "selected_lob": 1104,
    "with_threshold": 1076
  },
  "results_sha256": "00a0811e8808c03159f78adb984916c250d228dc0015f02dec374f769a05a333"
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
         str(HERE / "BookstepFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("bookstep"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("loop","ctx.seenDirectAssets[1].count(book_.out) != 0u","false"),
        ("no_ripple","(cur > *prev) ? lsfHighNoRipple","(cur < *prev) ? lsfHighNoRipple"),
        ("self","defaultPath_ && offer.quality() >= qualityThreshold_","false"),
        ("threshold","!defaultPath_ || quality >= qualityThreshold_","!defaultPath_ || quality > qualityThreshold_"),
        ("deliver","asset == strandDeliver_ && mptIssue.getIssuer() == dstAccount",
         "mptIssue.getIssuer() == dstAccount"),
        ("transfer","if (prevStep_->bookStepBook())","if (false)"),
        ("auth_view","sb.rules().enabled(featureMPTokensV2) ? sb : afView","afView"),
        ("zero_clip","offers.ownerFundsUnchanged());","true);"),
        ("quality_change","else if (*ofrQ != offer.quality())","else if (false)"),
        ("stale","if (staleTip)","if (false)"),
        ("ranked","if (strandsRanked && *ofrQ != *rankedQ","if (false && *ofrQ != *rankedQ"),
        ("callback","(!callbackEntered && sb.rules().enabled(fixCleanup3_5_0))",
         "sb.rules().enabled(fixCleanup3_5_0)"),
        ("mpt_round","tryMulRatio(ofrAmt.out, ofrOutRate, QUALITY_ONE, /*roundUp*/ true)",
         "tryMulRatio(ofrAmt.out, ofrOutRate, QUALITY_ONE, false)"),
        ("cap","else if (maxIn_ && ofrAmt.in > *maxIn_)","else if (false)"),
        ("tie","ammOffer->quality() > lobQuality","ammOffer->quality() >= lobQuality"),
        ("quality_overflow","if (v.rules().enabled(fixCleanup3_5_0))","if (false)"),
        ("quality_domain","book_.domain && view.rules().enabled(fixCleanup3_3_0)","false"),
        ("waiver","waiveFee == WaiveTransferFee::No","true"),
        ("curve","qf.combine(*res);","(void)qf;")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-bookstep-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



