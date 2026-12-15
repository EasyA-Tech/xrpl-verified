"""Offline Payment::doApply comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../PaymentApplyNative.md.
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
    "payment": ("src/libxrpl/tx/transactors/payment/Payment.cpp",
        "4f6ebbea5bbd4a032603fdc70f32594b3a58bb52220e48a0ecd5331630533847"),
    "st": ("src/libxrpl/protocol/STAmount.cpp",
        "cacae816b92a36f51c63f80a5ccded482bd2538a50c1d39f6e47b98ba3a814b6"),
    "flags": ("include/xrpl/protocol/TxFlags.h",
        "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "ledger": ("include/xrpl/protocol/LedgerFormats.h",
        "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "mpt": ("include/xrpl/protocol/MPTAmount.h",
        "23438f4e1b901d8c008205b4e5d5686b6a0cb7a4fc6ba9c52b770b8170fe921e"),
    "call": ("src/libxrpl/tx/paths/RippleCalc.cpp",
        "f09712da86601a6c37ae24c05d7ae009c8ebbf61243a970cc1e9923ea2266e88"),
    "header": ("include/xrpl/tx/paths/RippleCalc.h",
        "94b2bb531d7b088c52017cf84f1c1c1e8a0c81efa94f954099396a62f2e37b8f"),
    "asset": ("include/xrpl/protocol/Asset.h",
        "01d9586da2e977e63127b1f69087934479dc276d232dfac8f88cc2f188a66638"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
    "ratio": ("src/libxrpl/protocol/Quality.cpp",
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
    constants=""
    for name in ["tfPartialPayment","tfLimitQuality","tfNoRippleDirect","tfSponsorCreatedAccount",
                 "lsfPasswordSpent"]:
        field="ledger" if name.startswith("lsf") else "flags"
        value,=re.findall(r"(?:LSF|TF)_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",raw[field].decode())
        constants+=f"constexpr U32 {name}={value};\n"
    parts={
        "payment":cut("payment",63,84)+cut("payment",527,877),
        "compare":cut("st",90,110)+cut("st",1055,1094),
        "flags":constants,
        "mpt":cut("mpt",154,189).replace(
                                            "r.convert_to<MPTAmount::value_type>()",
                                            "static_cast<MPTAmount::value_type>(r)"),
        "call":cut("call",20,115), "header":cut("header",17,114),
        "same":cut("asset",285,305), "ter":cut("ter",22,383)+cut("ter",679,690),
        "mode":cut("steps",41,41), "amounts":cut("quality",27,69),
        "ratio":cut("ratio",21,23)+cut("quality",81,81),
    }
    adapter = (HERE / "paymentapply.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["domain","creation","xrp","path","receipt","gate","fixed","legacy","send"]
U32=2**32-1
MAX=2**63-1
ONE=10**9


def cases():
    rows=set()
    cross=itertools.product
    def put(group,target=1,want=9,cap=0,budget=12,low=0,minimum=0,paths=0,domain=0,
            flags=0,gates=0,mask=3,owner=40,sender=0,dest=0,pre=50,base=10,reserve=15,
            fee=2,sb=48,db=4,count=0,deposit=0,src_auth=0,dst_auth=0,transfer=0,
            rate=1250000000,cost=12,delivery=7,send=0,flow=0,actual=0,got=9,exception=0):
        rows.add((group,target,want,cap,budget,low,minimum,paths,domain,flags<<16,gates,
                  mask,owner,sender,dest,pre,base,reserve,fee,sb,db,count,
                  deposit,src_auth,dst_auth,transfer,rate,cost,delivery,send,flow,
                  actual or target,got,exception))
    # gates: domain cleanup, MPT v2, transfer calculation fix, delivered metadata fix.
    # mask: source, destination, pseudo, password, other payer, open, frozen, same account.
    for target,g,domain,owner,src,dst,mask in cross([1,2,4],range(4),[0,25],
            [0,11,30,40],[0,148],[0,139],[1,3,131]):
        if mask==131 and (target==1 or (target==4 and not (g&2))):continue
        put(0,target,gates=g,domain=domain,owner=owner,sender=src,dest=dst,mask=mask)
    for target,g,mask,count,flags,deposit in cross([1,2,4],[0,2],range(4),
            [0,1,U32-1,U32],[0,8],[0,139]):
        put(1,target,gates=g,mask=mask,count=count,flags=flags,deposit=deposit)
    for mask,want,db,pre,fee,deposit in cross([1,3,7,11,15,19,27],[1,9,10,11,20],
            [0,10,11],[10,19,20,24,25,26,29,30,31,50],[2,15,20],[0,139]):
        put(2,want=want,db=db,mask=mask,pre=pre,fee=fee,deposit=deposit)
    for (target,cap),path,flags,g,domain,deposit,mask in cross(
            [(1,0),(1,2),(2,0),(2,1),(2,6),(4,0),(4,4),(4,1)],range(4),range(8),
            [0,2],[0,25],[0,139],[3,35]):
        if target==4 and not g:continue
        put(3,target,cap=cap,paths=path,flags=flags,gates=g,domain=domain,deposit=deposit,mask=mask)
    for target,actual,minimum,got,code,exception in cross([1,2,4],[1,2,3,4,6,7],
            [None,0,5,7,9],[0,4,5,6,9,10],[-100,-99,-94,-1,0,101,128,144],range(2)):
        put(4,target,low=target if minimum is not None else 0,minimum=minimum or 0,paths=2,
            flags=2,gates=2,flow=code,actual=actual,got=got,exception=exception)
    for target,mask,g,src,dst,transfer,deposit in cross([4,9,10],[3,67],[0,4],
            [0,134],[0,135],[0,145],[0,139]):
        put(5,target,mask=mask,gates=g,src_auth=src,dst_auth=dst,transfer=transfer,deposit=deposit)
    for target,g,want,budget,minimum,rate,flags in cross([4,9,10],[4,12],
            [1,2,7,MAX//2,MAX],[0,1,2,7,8,9,MAX-1,MAX],[None,1,7],
            [ONE,ONE+1,1250000000,2*ONE,U32],[0,2]):
        put(6,target,want,cap=target,budget=budget,low=target if minimum is not None else 0,
            minimum=minimum or 0,flags=flags,gates=g,rate=rate)
    # Old multiply and divide are supplied observations. A negative marker denotes a throw.
    for g,flags,budget,cost,delivery,minimum in cross([0,8],[0,2],[0,7,8,10,11,12],
            [-1,9,10,11],[-1,0,6,7,9],[None,1,7]):
        put(7,4,cap=4,budget=budget,flags=flags,gates=g,cost=cost,delivery=delivery,
            low=4 if minimum is not None else 0,minimum=minimum or 0)
    for g,flags,budget,code in cross([0,4,8,12],[0,2],[1,9,10,12],[0,101,128,139,159,-94]):
        put(8,4,cap=4,budget=budget,flags=flags,gates=g,send=code)
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the PaymentApply fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["PaymentApply"]:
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
    codes=Counter()
    for row,line in zip(rows,outputs):
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        group,code,threw,raw,applied,inserted,updated,sponsored,checked,attempt,n,flow,metadata=out[:13]
        if group!=row[0]:raise SystemExit("Wrong result group")
        codes["threw" if threw else str(code)]+=1
        events["applied"]+=applied
        events["insert"]+=inserted
        events["sponsor"]+=sponsored
        events["update"]+=updated
        events["deposit"]+=checked
        events["token_send"]+=attempt
        events["token_applied"]+=raw==902
        events["flow"]+=flow
        events["flow_threw"]+=flow and row[-1]
        events["flow_applied_before_error"]+=flow and applied and (threw or code!=0)
        events["delivery"]+=metadata
        events["cleanup_calls"]+=out[13+6*metadata]
        if sponsored and not inserted:raise SystemExit("Unexpected sponsor update")
    return {"cases":len(rows),"groups":dict(groups),"events":dict(events),"codes":dict(codes)}


EXPECTED = {
  "cases": 28636,
  "cases_sha256": "6659354e032fca925240a6e3268e5f7a78d9ad8cc49e13b73237f5ed26676340",
  "codes": {
    "-100": 540,
    "-192": 96,
    "-94": 18,
    "0": 9006,
    "101": 4655,
    "104": 3102,
    "128": 2160,
    "134": 96,
    "135": 48,
    "139": 3141,
    "144": 4932,
    "145": 24,
    "148": 60,
    "192": 2,
    "threw": 756
  },
  "control_disagreements": {
    "auth": 96,
    "cleanup": 228,
    "count": 36,
    "default": 800,
    "delivery": 8,
    "duplicate": 24,
    "failed": 18,
    "freeze": 2,
    "implicit": 3514,
    "metadata": 580,
    "old": 276,
    "owner": 108,
    "partial": 362,
    "password": 719,
    "paths": 3264,
    "payer": 330,
    "reserve": 1740,
    "retry": 1620,
    "round": 64,
    "sequence": 1350,
    "sponsor": 96,
    "threshold": 378,
    "v2": 3453,
    "zero": 212
  },
  "events": {
    "applied": 15251,
    "cleanup_calls": 216,
    "delivery": 724,
    "deposit": 22486,
    "flow": 10807,
    "flow_applied_before_error": 8476,
    "flow_threw": 4320,
    "insert": 1350,
    "sponsor": 36,
    "token_applied": 4444,
    "token_send": 4534,
    "update": 27070
  },
  "groups": {
    "creation": 384,
    "domain": 960,
    "fixed": 7200,
    "gate": 192,
    "legacy": 1440,
    "path": 3328,
    "receipt": 8640,
    "send": 192,
    "xrp": 6300
  },
  "results_sha256": "c635cff41b125c291eef9a9f212aaa12adbdb9a7927696149a54e4de8db7c309"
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
         str(HERE / "PaymentApplyFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("paymentapply"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("cleanup","if (ctx_.tx.isFieldPresent(sfDomainID) && ctx_.view().rules().enabled(fixCleanup3_4_0))","if (false)"),
        ("owner","if (sleDomain->getAccountID(sfOwner) == acct)","if (false)"),
        ("duplicate","accountID_ == destination ? senderErr : cleanupFor(destination)","cleanupFor(destination)"),
        ("sequence","sleDst->setFieldU32(sfSequence, view().seq());","sleDst->setFieldU32(sfSequence, 1);"),
        ("sponsor","if (ctx_.tx.isFlag(tfSponsorCreatedAccount))","if (false)"),
        ("count","currentSponsoringAccountCount + 1","currentSponsoringAccountCount"),
        ("paths","(hasPaths || sendMax || !dstAmount.native())","(sendMax || !dstAmount.native())"),
        ("v2","(!isDstMPT || mpTokensV2)","(!isDstMPT)"),
        ("implicit","Issue{issue.currency, account}","Issue{issue.currency, issue.account}"),
        ("default","rcInput.defaultPathsAllowed = defaultPathsAllowed;","rcInput.defaultPathsAllowed = true;"),
        ("delivery","rc.actualAmountOut < *deliverMin","!(rc.actualAmountOut > *deliverMin)"),
        ("retry","if (isTerRetry(terResult))","if (false)"),
        ("auth","requireAuth(view(), mptIssue, accountID_)","tesSUCCESS"),
        ("freeze","if (isAnyFrozen(view(), {accountID_, dstAccountID}, mptIssue))","if (false)"),
        ("round","tryMulRatio(dstAmount.mpt(), rate.value, QUALITY_ONE, true)",
         "tryMulRatio(dstAmount.mpt(), rate.value, QUALITY_ONE, false)"),
        ("partial","mulRatio(maxSourceAmount.mpt(), QUALITY_ONE, rate.value, false)",
         "mulRatio(maxSourceAmount.mpt(), QUALITY_ONE, rate.value, true)"),
        ("zero","if (amountDeliver <= beast::kZero)","if (false)"),
        ("old","if (partialPaymentAllowed && requiredMaxSourceAmount > maxSourceAmount)","if (false)"),
        ("metadata","if (view().rules().enabled(fixMPTDeliveredAmount) && amountDeliver != dstAmount)","if (false)"),
        ("failed","res == tecINSUFFICIENT_FUNDS || res == tecPATH_DRY","res == tecPATH_DRY"),
        ("payer","accountIsPayer ? std::max(reserve, ctx_.tx.getFieldAmount(sfFee).xrp()) : reserve","reserve"),
        ("threshold","if (preFeeBalance_ < dstAmount.xrp() + minRequiredFunds)",
         "if (preFeeBalance_ <= dstAmount.xrp() + minRequiredFunds)"),
        ("reserve","if (dstAmount > dstReserve || sleDst->getFieldAmount(sfBalance) > dstReserve)","if (true)"),
        ("password","sleDst->clearFlag(lsfPasswordSpent);","(void)0;")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-paymentapply-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



