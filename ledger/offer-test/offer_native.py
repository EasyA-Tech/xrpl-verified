"""Verify OfferCancel and selected OfferCreate projections against Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler with std::views::reverse.
Only temporary build products are written. See ../OfferNative.md.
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
    "cancel": ("src/libxrpl/tx/transactors/dex/OfferCancel.cpp",
        "e3f400b0b9efb578569a0475163df0d58ed6226f931794aaa982801e622b9a01"),
    "helper": ("src/libxrpl/ledger/helpers/OfferHelpers.cpp",
        "a117d964f60ee7bcb135d3eeb1cfba9e3b99cb1c62d2c943b0f5c742dffbcd4c"),
    "create": ("src/libxrpl/tx/transactors/dex/OfferCreate.cpp",
        "90a7466883dd6e2182e22aae08e99e7838e0ddb8ac8456d3e945e2373cb96ac7"),
    "amount": ("include/xrpl/protocol/STAmount.h",
        "2547d0a51cec07ece5b3f8a43e916677b8d7f31d3a8c94c7c8d90184ea4f880f"),
    "issue": ("include/xrpl/protocol/Issue.h",
        "2f9ca987af52f6cabd23de114ccb37bfd469bce471c9549a1789cffb76f4b040"),
    "issueCpp": ("src/libxrpl/protocol/Issue.cpp",
        "78f4b4eab9ec377fe25f48ed4b931cf4ad559cf2f4faccea59ccaee842658b59"),
    "asset": ("include/xrpl/protocol/Asset.h",
        "01d9586da2e977e63127b1f69087934479dc276d232dfac8f88cc2f188a66638"),
    "assetCpp": ("src/libxrpl/protocol/Asset.cpp",
        "aeb008d99ec6c9c06d45de2475383ad6677d50ee27ae51319b2a33176f26097f"),
    "currency": ("src/libxrpl/protocol/UintTypes.cpp",
        "15d25733a863637b400bf8a666c316e4ec0d48c6ab986fd280ab877892f3e31b"),
    "flags": ("include/xrpl/protocol/TxFlags.h",
        "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "ledger": ("include/xrpl/protocol/LedgerFormats.h",
        "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "view": ("include/xrpl/ledger/View.h",
        "4aced3250f6aa7ba5d0e7b5c4252c3ea498df64f158a11786b589c319c93b753"),
    "expired": ("src/libxrpl/ledger/View.cpp",
        "58224c1a781daaa71c4ee512f90c7bdfdcb58fb0fff9779dbd264d480e7bfaa8"),
    "retry": ("include/xrpl/ledger/ApplyView.h",
        "5456e01fe365c5c11a2f94bf13ec0152a1c66dffadaf298c6169df61702495c2"),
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
    flags = cut("flags",40,46)+cut("flags",85,85)+cut("flags",95,101).rstrip().removesuffix("\\")
    flags += "\n"+cut("flags",259,277)+cut("flags",349,359)
    ledger = ""
    for name in ["lsfDisallowIncomingTrustline","lsfRequireAuth","lsfLowAuth","lsfHighAuth",
                 "lsfLowDeepFreeze","lsfHighDeepFreeze","lsfHybrid"]:
        value, = re.findall(r"LSF_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",src("ledger"))
        ledger += f"constexpr U32 {name} = {value};\n"
    parts = {
        "cancel":cut("cancel",16,70), "delete":cut("helper",17,63),
        "create":cut("create",59,397),
        "flags":flags, "ledger":ledger, "retry":cut("retry",37,37),
        "expiry":cut("view",44,44)+cut("view",70,74)+cut("expired",53,68),
        "issue":cut("issue",78,82)+cut("issueCpp",53,57),
        "bad":cut("asset",35,44)+cut("currency",112,117),
        "asset":cut("assetCpp",20,24)+cut("asset",229,245)+cut("asset",277,283),
        "native":cut("asset",124,130), "max":cut("amount",72,72),
        "amount":cut("amount",470,481)+cut("amount",515,527)+cut("amount",615,619),
        "ter":cut("ter",22,383), "success":cut("ter",685,690)
    }
    adapter = (HERE / "offer.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

def cases():
    samples=set()
    bits=[0,1]
    high=2**32-1
    def opt(n):
        return 0 if n is None else n+1
    def cancel(mode="C",offer=5,sequence=6,exists=1,state=1,sponsor=0,success=(1,1)):
        if not state and sponsor:
            return
        samples.add((mode,offer,opt(sequence),exists,state,sponsor,len(success),*success))
    for offer,seq,state in itertools.product([0,1,4,5,6,high-1,high],
                                             [None,0,1,4,5,6,high],range(7)):
        cancel(offer=offer,sequence=seq,state=state,success=[1]*5)
    # Ordinary, domain and hybrid data. Exercise short and excess outcome lists.
    for state,sponsor in itertools.product(range(7),[0,30]):
        for n in range(7):
            for outcomes in itertools.product(bits,repeat=n):
                cancel(state=state,sponsor=sponsor,success=outcomes)
                cancel(mode="D",state=state,sponsor=sponsor,success=outcomes)
        for exists in bits:
            cancel(exists=exists,state=state,sponsor=sponsor,success=[1]*5)
            cancel(mode="A",exists=exists,state=state,sponsor=sponsor,success=[1]*5)

    # Amount fields are MPT bit, currency or sequence, issuer, mantissa, sign.
    xrp=(0,0,0,100,0)
    usd=(0,7,15,10**15,0)
    eur=(0,8,5,10**15,0)
    mpt=(1,9,15,100,0)
    mine=(1,9,10,100,0)
    def flight(rules=7,flags=0,domain=None,expiry=None,seq=None,pays=usd,gets=xrp):
        samples.add(("F",rules,flags,opt(domain),opt(expiry),opt(seq),*pays,*gets))

    for rules,flags,domain,expiry,seq in itertools.product(
            range(8),range(32),[None,0,8],[None,0,100],[None,0,1]):
        flight(rules,flags<<16,domain,expiry,seq)
    amounts=[xrp,usd,eur,mpt,mine,(0,7,10,10**15,0),(1,8,15,1,0),
             (0,0,0,10**17,0),(0,0,0,10**17+1,0),(0,0,0,10**17+1,1),
             (0,7,0,10**15,0),(0,0,15,1,0),(1,9,0,1,0),(0,0x5852500000000000,15,10**15,0)]
    for a in [xrp,usd,mpt]:
        amounts.extend([(*a[:3],0,0),(*a[:4],1)])
    for p,g,rules in itertools.product(amounts,amounts,range(4)):
        flight(rules,pays=p,gets=g)
    for p,g,rules,flag in itertools.product([xrp,mpt],[usd,mine],range(4),
                                             [1,0x200000,0x80000000,0xc0100000,high]):
        flight(rules,flag,8,pays=p,gets=g)

    def claim(rules=31,domain=None,expiry=None,seq=None,pays=usd,gets=xrp,account=6,
              frozen_p=0,frozen_g=0,funded=1,close=100,retry=0,issuer=1,auth=0,
              disallow=0,amm=0,lp=0,line=0,low=0,high=0,deep_low=0,deep_high=0,
              weak=0,frozen=0,owner=None,valid=0,member=0,trade_p=0,trade_g=0):
        samples.add(("P",rules,opt(domain),opt(expiry),opt(seq),*pays,*gets,
                     opt(account),frozen_p,frozen_g,funded,close,retry,issuer,auth,disallow,
                     amm,lp,line,low,high,deep_low,deep_high,weak,frozen,
                     opt(owner),valid,member,trade_p,trade_g))
    # Independent observations of funding, freeze, cancel sequence and expiration.
    for (p,g),account,fp,fg,funded,seq,expiry in itertools.product(
            [(usd,xrp),(xrp,usd),(usd,mpt),(usd,mine)],
            [None,6],[0,137],[0,192],bits,[None,5,6,7],[None,99,100,101]):
        claim(pays=p,gets=g,account=account,frozen_p=fp,frozen_g=fg,funded=funded,
              seq=seq,expiry=expiry)
    for rules,owner,valid,member,tp,tg in itertools.product(
            [7,31],[None,10,15],[0,134,148,144],bits,[0,139],[0,192]):
        claim(rules=rules,domain=77,owner=owner,valid=valid,member=member,trade_p=tp,trade_g=tg)
    # IOU authorization in both directions and amendment-dependent LP token results.
    lines=[(0,0,0,0,0)]+[(1,l,h,d,e) for l,h,d,e in itertools.product(bits,repeat=4)]
    for p,rules,retry,auth,disallow,(line,low,up,dl,dh),(amm,lp) in itertools.product(
            [usd,eur],[7,15,23,31],bits,bits,bits,lines,
            [(0,0),(1,0),(1,134),(1,135),(1,137)]):
        claim(rules=rules,pays=p,retry=retry,auth=auth,disallow=disallow,amm=amm,lp=lp,
              line=line,low=low,high=up,deep_low=dl,deep_high=dh)
    for p,retry,issuer,expiry,auth in itertools.product(
            [usd,eur,(0,7,10,10**15,0)],bits,bits,[None,100,101],bits):
        if p[2]==10 and not issuer:
            continue
        claim(pays=p,retry=retry,issuer=issuer,expiry=expiry,auth=auth)
    for p,retry,issuer,weak,frozen in itertools.product(
            [mpt,mine],bits,bits,[0,134,135],[0,192]):
        if p==mine and not issuer:
            continue
        claim(pays=p,retry=retry,issuer=issuer,weak=weak,frozen=frozen)
    return sorted(samples)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the offer fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["OfferCancel","OfferCreate"]:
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
    names={"C":"cancel","A":"apply_direct","D":"delete_direct","F":"create_flight",
           "P":"create_claim"}
    counts=Counter()
    statuses={k:Counter() for k in ["create_flight","create_claim","accept","cancel_flight",
                                  "cancel_claim","cancel_apply","apply_direct","delete_direct"]}
    def status(name,code):
        if code!=999:
            statuses[name][str(code)]+=1
    extras=Counter()
    calls=Counter()
    deletions=Counter()
    for row,line in zip(rows,outputs):
        mode=row[0]
        counts[names[mode]]+=1
        result=list(map(int,line.split()))
        if mode=="F":
            extra,mask,flight,spend=result
            status("create_flight",flight)
            extras[str(extra)]+=1
            if mask not in [0x3fe0ffff,0x3ff0ffff]:
                raise SystemExit("Bad offer flag mask")
            expected=0 if row[-5] or row[-4] else (-row[-2] if row[-1] else row[-2])
            if spend!=expected:
                raise SystemExit("Incorrect native maximum")
        elif mode=="P":
            accept,claim=result
            status("accept",accept)
            status("create_claim",claim)
        else:
            f,c,a,delta,present,sponsor,n,*attempts=result
            if mode=="C":
                status("cancel_flight",f)
                status("cancel_claim",c)
                status("cancel_apply",a)
            else:
                status(names[mode],a)
            state=row[4]
            refs=[(0,10,7),(1,101,9)]+[(1,201+i,11+i) for i in range(state-3)]
            if n>len(refs) or attempts!=[x for ref in refs[:n] for x in ref]:
                raise SystemExit("Unexpected directory attempt order")
            if delta!=present-int(bool(state)) or (a and delta) or sponsor!=(row[5] if present else 0):
                raise SystemExit("Bad retained row or count")
            if delta:
                if n!=len(refs):
                    raise SystemExit("Missing directory attempts")
                deletions[names[mode]]+=1
            if mode=="C":
                calls[str(n)]+=1
    return {"cases":len(rows),"by_kind":dict(counts),"phase_status":statuses,
            "extra_features":dict(extras),"deletions":dict(deletions),
            "cancel_attempt_count":dict(calls)}


EXPECTED = {
  "by_kind": {
    "apply_direct": 26,
    "cancel": 2000,
    "create_claim": 6741,
    "create_flight": 8588,
    "delete_direct": 1651
  },
  "cancel_attempt_count": {
    "0": 416,
    "1": 768,
    "2": 600,
    "3": 136,
    "4": 56,
    "5": 24
  },
  "cases": 19006,
  "cases_sha256": "2c28165559af170535eb1a26728e5f0ef95ced8fd0031e32e8cfcf55b427f421",
  "control_disagreements": {
    "authorization": 1152,
    "domain": 4,
    "expiry": 29,
    "funding": 16,
    "hybrid_flag": 4294,
    "native_limit": 140,
    "order": 272,
    "owner_count": 544,
    "sequence": 35
  },
  "deletions": {
    "apply_direct": 12,
    "cancel": 296,
    "delete_direct": 236
  },
  "extra_features": {
    "0": 2767,
    "1": 5821
  },
  "phase_status": {
    "accept": {
      "-94": 302,
      "-95": 838,
      "-96": 18,
      "0": 1747,
      "133": 18,
      "134": 842,
      "135": 306,
      "137": 2412,
      "192": 2
    },
    "apply_direct": {
      "-192": 13,
      "0": 13
    },
    "cancel_apply": {
      "-192": 13,
      "-195": 1288,
      "0": 433
    },
    "cancel_claim": {
      "-283": 175,
      "-96": 42,
      "0": 1734
    },
    "cancel_flight": {
      "-283": 49,
      "0": 1951
    },
    "create_claim": {
      "-283": 40,
      "-94": 300,
      "-95": 838,
      "-96": 526,
      "0": 824,
      "103": 48,
      "133": 14,
      "134": 842,
      "135": 304,
      "137": 2668,
      "139": 144,
      "148": 39,
      "192": 154
    },
    "create_flight": {
      "-275": 36,
      "-276": 2320,
      "-283": 768,
      "-292": 756,
      "-294": 120,
      "-296": 1152,
      "-297": 168,
      "-298": 304,
      "-299": 1152,
      "0": 1812
    },
    "delete_direct": {
      "-195": 1288,
      "0": 363
    }
  },
  "results_sha256": "0da8edfae688c26b93d7ccde3cc79e88ca8bbb06bad1d26c12a08c15718a4538"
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
         str(HERE / "OfferFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("offer"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("sequence","(*sle)[sfSequence] <= offerSequence","(*sle)[sfSequence] < offerSequence"),
        ("owner_count","view, owner, sle, 1, j","view, owner, sle, 0, j"),
        ("order","for (auto const& bookDir : additionalBookDirs)",
         "for (auto const& bookDir : std::views::reverse(additionalBookDirs))"),
        ("hybrid_flag","return tfOfferCreateMask;","return tfOfferCreateMask | tfHybrid;"),
        ("native_limit","value.mantissa() <= STAmount::kMaxNativeN",
         "value.mantissa() < STAmount::kMaxNativeN"),
        ("expiry","view.parentCloseTime() >= boundary","view.parentCloseTime() > boundary"),
        ("authorization","canonicalGt ? lsfLowAuth : lsfHighAuth",
         "canonicalGt ? lsfHighAuth : lsfLowAuth"),
        ("domain","!isTesSuccess(err) && err != tecEXPIRED","!isTesSuccess(err)"),
        ("funding","!saTakerGets.holds<MPTIssue>() || saTakerGets.getIssuer() != id",
         "true")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-offer-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()


