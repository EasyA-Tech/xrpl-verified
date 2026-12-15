"""Offline Payment preflight and preclaim comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../PaymentCheckNative.md.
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
    "paymentH": ("include/xrpl/tx/transactors/payment/Payment.h",
        "cea3710de31464d1d924f7a278a71135cc012c56f3e633eb97cbb88dee6ee540"),
    "st": ("src/libxrpl/protocol/STAmount.cpp",
        "cacae816b92a36f51c63f80a5ccded482bd2538a50c1d39f6e47b98ba3a814b6"),
    "amount": ("include/xrpl/protocol/STAmount.h",
        "2547d0a51cec07ece5b3f8a43e916677b8d7f31d3a8c94c7c8d90184ea4f880f"),
    "flags": ("include/xrpl/protocol/TxFlags.h",
        "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "ledger": ("include/xrpl/protocol/LedgerFormats.h",
        "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "asset": ("include/xrpl/protocol/Asset.h",
        "01d9586da2e977e63127b1f69087934479dc276d232dfac8f88cc2f188a66638"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "path": ("include/xrpl/protocol/STPathSet.h",
        "8c130f138ef88d3f3c65fe4d34513138bb02350c2c922ed6a06beeab6edc56c5"),
    "cred": ("src/libxrpl/ledger/helpers/CredentialHelpers.cpp",
        "08c80675d80851b1e87b38e06888cc0eb61d09ea6f4f12af7d880bbd34c0c7b6"),
    "dex": ("src/libxrpl/ledger/helpers/PermissionedDEXHelpers.cpp",
        "ce6968b0193d31c0e167dc6671e6dcbd14f48178f2d044b03d58345dc35c4677"),
    "protocol": ("include/xrpl/protocol/Protocol.h",
        "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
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
                 "lsfRequireDestTag","lsfAccepted"]:
        field="ledger" if name.startswith("lsf") else "flags"
        value,=re.findall(r"(?:LSF|TF)_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",raw[field].decode())
        constants+=f"constexpr U32 {name}={value};\n"
    parts={
        "payment":cut("payment",49,295)+cut("payment",384,525),
        "limits":cut("paymentH",21,25),
        "compare":cut("st",90,110)+cut("st",1055,1094),
        "flags":cut("flags",40,46)+constants,
        "same":cut("asset",269,305), "ter":cut("ter",22,383)+cut("ter",679,690),
        "limit":cut("amount",72,72), "legal":cut("amount",615,619),
        "canonical":cut("path",682,692),
        "credential":cut("protocol",284,284)+cut("cred",38,45)+cut("cred",131,247),
        "dex":cut("dex",21,54),
    }
    adapter = (HERE / "paymentcheck.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["types","amounts","minimum","features","opening","limits","credential","domain"]
NATIVE=10**17


def cases():
    rows=set()
    cross=itertools.product
    def put(group,target=1,want=10,cap=0,budget=11,low=0,minimum=9,count=-1,
            length=2,bad=0,domain=-1,flags=0,gates=511,mask=1,ids=0,cred=3,
            owner=40,src=5,dst=5,dest=30):
        if gates&8 and not gates&16 and domain==0:
            raise ValueError("Unreachable legacy domain assertion")
        rows.add((group,dest,target,want,cap,budget,low,minimum,count,length,bad,
                  domain,flags<<16,gates,mask,ids,cred,owner,src,dst))
    # gates: tokens v1/v2, sponsor, cleanup 3.2/3.4/3.5, credentials, DEX, batch v1.1.
    # mask: destination exists, open, parent batch, destination requires tag, tag present.
    for target,cap,g,flags,count,dest in cross([1,2,4,11,12],[0,1,2,4,6,7,11,12],
            [0,1,3,7],range(16),[-1,1],[11,30]):
        put(0,target,cap=cap,gates=g,flags=flags,count=count,dest=dest)
    for target,cap,dest in cross([1,2,4],[0,1,2,4],[0,11,30]):
        def samples(t):
            return [-1,0,1,10]+([NATIVE-1,NATIVE,NATIVE+1] if t==1 else [])
        for a,b in cross(samples(target),samples(cap) if cap else [0]):
            put(1,target,a,cap,b,dest=dest)
    for target,low,minimum,gates,flags,cap in cross([1,2,3,4,12],
            [1,2,3,4,5,6,7,8,11,12],[-1,0,9,10,11],[1,3],[0,2],[0,1,2,4]):
        put(2,target,cap=cap,low=low,minimum=minimum,gates=gates,flags=flags)
    for cap,minimum in cross([0,2],[NATIVE-1,NATIVE,NATIVE+1]):
        put(2,1,NATIVE,cap,low=1,minimum=minimum,flags=2)
    for target,domain,ids,gates in cross([1,2,4],[-1,0,50],[0,3],range(256)):
        if gates&8 and not gates&16 and domain==0:continue
        put(3,target,domain=domain,ids=ids,gates=gates)
    for target,want,flags,gates,mask in cross([1,2,4],[1,9,10,11],[0,2,8,10],[255,511],range(32)):
        put(4,target,want,flags=flags,gates=gates,mask=mask)
    for target,count,length,bad,gates,mask,ids in cross([1,2,4],[0,1,6,7],
            [0,1,8,9],range(2),[223,255,479,511],[1,3,5,7],[0,3]):
        put(5,target,count=count,length=length,bad=bad,gates=gates,mask=mask,ids=ids,cred=0)
    for ids,cred,gates,domain,mask in cross(range(9),range(10),[0,16,239,511],[-1,25],[1,3,9]):
        put(6,2,ids=ids,cred=cred,gates=gates,domain=domain,mask=mask,src=0)
    # Two base-six digits choose missing, unaccepted, expired unaccepted,
    # expired accepted, equal-time accepted, or unbounded accepted for each rule.
    for src,dst,owner,gates in cross(range(36),range(36),[0,11,30,40],[239,511]):
        put(7,2,domain=52,src=src,dst=dst,owner=owner,gates=gates)
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the payment preflight and preclaim fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["ApplyPaymentClaim"]:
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
    flight=Counter()
    claim=Counter()
    results=Counter()
    for row,line in zip(rows,outputs):
        group,spend,extra,mask,early,late=map(int,line.split())
        if group!=row[0]:
            raise SystemExit("Wrong group")
        groups[GROUPS[group]]+=1
        flight[str(early)]+=1
        claim[str(late)]+=1
        results["nonzero_spend"]+=int(spend!=0)
        results["extra_disabled"]+=1-extra
        results["token_mask"]+=int(mask==0x3ffdffff)
        results["all_pass"]+=int(extra and not (mask&row[12]) and not early and not late)
    return {"cases":len(rows),"groups":dict(groups),"results":dict(results),
            "preflight":dict(flight),"preclaim":dict(claim)}


EXPECTED = {
  "cases": 37862,
  "cases_sha256": "db74577c906eb3bf265a35ad0fa3e4ca91d002b6a673bd74f6226e592b49a840",
  "control_disagreements": {
    "accepted": 152,
    "bad": 1808,
    "batch": 32,
    "canonical": 288,
    "cap": 65,
    "close": 927,
    "consistent": 692,
    "count": 360,
    "destination": 210,
    "domain_zero": 320,
    "duplicates": 240,
    "expired": 1488,
    "extra": 1200,
    "feature": 1216,
    "legacy": 833,
    "length": 240,
    "mask": 3552,
    "minimum": 25,
    "owner": 256,
    "positive": 48,
    "reserve": 44,
    "self": 66,
    "spend": 4633,
    "sponsor": 3328,
    "tag": 912,
    "zero": 360
  },
  "groups": {
    "amounts": 720,
    "credential": 2160,
    "domain": 10368,
    "features": 4224,
    "limits": 3072,
    "minimum": 4006,
    "opening": 3072,
    "types": 10240
  },
  "preclaim": {
    "-176": 144,
    "-177": 32,
    "-393": 128,
    "-397": 576,
    "0": 21650,
    "124": 1024,
    "125": 88,
    "139": 5596,
    "143": 912,
    "144": 192,
    "193": 1632,
    "200": 5888
  },
  "preflight": {
    "-273": 5056,
    "-275": 257,
    "-276": 1888,
    "-277": 150,
    "-278": 210,
    "-284": 1088,
    "-285": 375,
    "-286": 12,
    "-287": 312,
    "-288": 24,
    "-291": 288,
    "-297": 2256,
    "-298": 3339,
    "-299": 3224,
    "0": 19383
  },
  "results": {
    "all_pass": 9802,
    "extra_disabled": 3084,
    "nonzero_spend": 6483,
    "token_mask": 3552
  },
  "results_sha256": "003b03fb3d2a4bdca348dea83c0a9defd9ff5696f7b88e086921a14e739e8a7c"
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
         str(HERE / "PaymentCheckFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("paymentcheck"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("spend","? tx[sfSendMax] : tx[sfAmount]","? tx[sfAmount] : tx[sfAmount]"),
        ("extra","&& !ctx.rules.enabled(featureCredentials)","&& false"),
        ("mask","? kTfMptPaymentMaskV1 : tfPaymentMask","? tfPaymentMask : tfPaymentMask"),
        ("feature","!ctx.rules.enabled(featureMPTokensV1) && isDstMPT","false"),
        ("sponsor","!ctx.rules.enabled(featureSponsor)","false"),
        ("domain_zero","&& domainID && *domainID == beast::kZero","&& false"),
        ("consistent","(isDstMPT && dstAmount.asset() != maxSourceAmount.asset())","false"),
        ("cap","value.mantissa() <= STAmount::kMaxNativeN","value.mantissa() < STAmount::kMaxNativeN"),
        ("destination","if (!dstAccountID)","if (false)"),
        ("positive","if (hasMax && maxSourceAmount <= beast::kZero)","if (hasMax && maxSourceAmount < beast::kZero)"),
        ("bad","return badAsset() == asset;","return false;"),
        ("self","equalTokens(srcAsset, dstAsset)","srcAsset == dstAsset"),
        ("minimum","if (dMin > dstAmount)","if (!(dMin < dstAmount))"),
        ("canonical","return !elem.isNone();","return true;"),
        ("batch","return tefNO_DST_PARTIAL;","return telNO_DST_PARTIAL;"),
        ("reserve","if (dstAmount < STAmount(ctx.view.fees().reserve))","if (!(STAmount(ctx.view.fees().reserve) < dstAmount))"),
        ("tag","sleDst->isFlag(lsfRequireDestTag) &&","false &&"),
        ("count","paths.size() > kMaxPathSize","paths.size() >= kMaxPathSize"),
        ("length","path.size() > kMaxPathLength","path.size() >= kMaxPathLength"),
        ("duplicates","if (!ins)","if (false)"),
        ("zero","[](UInt256 const& id) { return id.isZero(); }","[](UInt256 const& id) { return false; }"),
        ("accepted","if (!sleCred->isFlag(lsfAccepted))","if (false)"),
        ("owner","if (sleDomain->getAccountID(sfOwner) == acct)","if (false)"),
        ("expired","&& err != tecEXPIRED","&& true"),
        ("close","return now > exp;","return now >= exp;"),
        ("legacy","return !credentials::checkExpired(*sleCred, view.header().parentCloseTime);","return true;")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-paymentcheck-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



