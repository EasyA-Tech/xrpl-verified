"""Offline OfferCreate pricing, placement and directory comparison with Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler supporting __int128.
Only temporary build products are written. See ../OfferPlacement.md.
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
    "ledger": ("include/xrpl/protocol/LedgerFormats.h",
        "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "view": ("include/xrpl/ledger/View.h",
        "4aced3250f6aa7ba5d0e7b5c4252c3ea498df64f158a11786b589c319c93b753"),
    "expired": ("src/libxrpl/ledger/View.cpp",
        "58224c1a781daaa71c4ee512f90c7bdfdcb58fb0fff9779dbd264d480e7bfaa8"),
    "quality": ("include/xrpl/protocol/Quality.h",
        "c59db9dc06fb316bd1c94accafbaa43badfeb93baaa688b02efd789fe85efb1e"),
    "mpt": ("include/xrpl/protocol/MPTAmount.h",
        "23438f4e1b901d8c008205b4e5d5686b6a0cb7a4fc6ba9c52b770b8170fe921e"),
    "parity": ("src/libxrpl/protocol/Rate2.cpp",
        "8afbb3a0b637cfc6e52d7cd03a15693ea5fd6b9904673d669acb31d438538af5"),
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
    for key,pattern,names in [
        ("flags","TF_FLAG",["tfPassive","tfImmediateOrCancel","tfFillOrKill","tfSell","tfHybrid"]),
        ("ledger","LSF_FLAG",["lsfPassive","lsfSell","lsfHybrid"])]:
        for name in names:
            value,=re.findall(pattern+r"\("+name+r",\s*(0x[0-9a-fA-F]+)\)",src(key))
            constants+=f"constexpr U32 {name}={value};\n"
    # The substitute wide integer is a compiler scalar with no convert_to method.
    ratio=cut("mpt",154,189).replace("r.convert_to<MPTAmount::value_type>()",
                                      "static_cast<MPTAmount::value_type>(r)")
    parts={
        "constants":constants,"ratio":ratio,"parity":cut("quality",81,81),
        "parityRate":cut("parity",12,12),"round":cut("round",170,200),
        "tick":cut("quality",96,97),"apply":cut("create",681,1124),
        "expiry":cut("view",44,44)+cut("view",70,74)+cut("expired",53,68),
        "ter":cut("ter",22,383),"success":cut("ter",685,690),
    }
    adapter = (HERE / "placement.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["flags","tick","flow","fee","directories","early","reserve","hybrid"]
def cases():
    samples=set()
    bits=[0,1]
    max32=(1<<32)-1
    cap=(1<<63)-1
    quality=(85<<56)+1234567890123456
    q2=(85<<56)+1235000000000000
    passive,ioc,fok,sell,hybrid=[1<<j for j in range(16,21)]
    def opt(n):
        return 0 if n is None else n+1
    def add(group,mode=3,flags=0,domain=0,expiry=0,seq=5,delete=0,
            pk=1,gk=0,p=200,g=100,pt=None,gt=None,q=quality,adj=76,new_q=q2,code=0,
            rp=None,np=0,rg=None,ng=0,opened=0,rate=10**9,creator=1,balance=102,
            owner=0,book=4,secondary=9,residual=None):
        rp=p if rp is None else rp
        rg=g if rg is None else rg
        if residual is None:
            residual=q if rp==p and rg==g else quality-2
        samples.add((group,mode,flags,domain,expiry,seq,delete,pk,gk,p,g,opt(pt),opt(gt),
                     q,adj,new_q,code,rp,np,rg,ng,opened,rate,creator,balance,
                     opt(owner),opt(book),opt(secondary),residual))
    # Apply stage in isolation, including flag combinations that admission would reject.
    for mode,flags,domain,(rp,rg) in itertools.product(
            range(4),range(32),[0,77],[(0,0),(0,100),(199,99),(200,100)]):
        add(0,mode,flags<<16,domain,rp=rp,rg=rg)
    # Probe each table entry and the exact modulus boundaries. Zero v2 rates skip the operation.
    for d in range(17):
        unit=10**(16-d)
        for m,flags in itertools.product(
                [10**15,10**15+unit-1,10**15+unit,10**15+unit+1,10**16-1],[0,sell]):
            if m>=10**16: continue
            add(1,flags=flags,pt=d,q=(85<<56)+m,rp=65,rg=30)
    # All ordered pairs of distinct issuer tick observations, with XRP or MPT ignored.
    for (pk,gk),pt,gt,flags,adj in itertools.product(
            [(1,2),(1,0),(0,2),(1,4),(3,2),(3,4)],
            [None,3,10,16],[None,5,12,16],[0,sell],[0,76]):
        add(1,flags=flags,pk=pk,gk=gk,pt=pt,gt=gt,adj=adj,rp=65,rg=30)
    for mode,(pk,gk),flags,adj,new_q in itertools.product(
            range(4),[(1,2),(1,4),(3,2)],[0,sell],[0,76],[0,q2]):
        add(1,mode,flags,pk=pk,gk=gk,pt=5,gt=9,q=quality,adj=adj,new_q=new_q)
        if mode&1:
            add(1,mode,flags,pk=pk,gk=gk,pt=5,gt=9,q=0,adj=adj,new_q=new_q)
    # Failure translation on open ledgers, full crosses, and projected negative outcomes.
    for code,opened,flags,(rp,np,rg,ng) in itertools.product(
            [0,105,121,134,148],bits,[0,fok,ioc],
            [(200,0,100,0),(100,0,50,0),(0,0,100,0),(200,0,0,0),
             (1,1,15,0),(200,0,1,1),(1,1,0,0)]):
        add(2,flags=flags,code=code,opened=opened,rp=rp,np=np,rg=rg,ng=ng)
    # The positive threshold proof specializes to each transfer-rate observation.
    for rate in [10**9,10**9+1,1250000000,1500000000,2*10**9,max32]:
        limit=cap*10**9//rate
        amounts={1,2,cap-1,cap,limit-1,limit,min(cap,limit+1)}
        for rp,mode,zero,partial in itertools.product(sorted(amounts),range(4),bits,bits):
            p=cap if partial else rp
            add(3,mode,pk=3,gk=2,p=p,rp=rp,rg=99 if partial else 100,rate=rate,
                q=0 if zero else quality)
    # Owner, primary and open-book page 0 are successes. None signals directory failure.
    for flags,domain,owner,book,other in itertools.product(
            [0,hybrid],[0,77],[None,0,7],[None,0,11],[None,0,13]):
        add(4,flags=flags,domain=domain,owner=owner,book=book,secondary=other)
    for expiry,delete,code in itertools.product([0,99,100,101,max32],range(4),[0,105]):
        add(5,expiry=expiry,delete=delete,code=code)
    for pays,creator,balance in itertools.product([0,199,200],bits,[0,100,101,102]):
        add(6,rp=pays,creator=creator,balance=balance)
    for mode,flags,seq,(pk,gk) in itertools.product(
            range(4),[0,passive,sell,passive|sell],[5,max32],
            [(0,1),(1,2),(0,4),(1,4),(3,2),(3,0),(3,4)]):
        add(7,mode,flags|hybrid,77,101,seq,pk=pk,gk=gk,rp=150,rg=70,owner=7,book=8,
            secondary=10,residual=quality+1)
    return sorted(samples)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the placement fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["OfferBuild"]:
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


def word(n,size):
    return n.to_bytes(size,"big")

def hash256(bs):
    return hashlib.sha512(bs).digest()[:32]

def directory(raw):
    p,g,d,q,page=raw
    def asset(i):
        code,issuer=[(0,0),(7,15),(8,5),(9,15),(10,5)][i]
        return word(code,4 if i>=3 else 20),word(issuer,20)
    x,a=asset(p)
    y,b=asset(g)
    if p<3 and g<3:
        body=x+y+a+b
    elif p<3:
        body=bytes([1])+x+y+b+a
    elif g<3:
        body=bytes([2])+x+a+y+b
    else:
        body=bytes([3])+x+a+y+b
    digest=hash256(word(0x42,2)+body+(word(d,32) if d else b""))
    return [int.from_bytes(digest[:24]+word(q,8),"big"),page]

def coordinates(line):
    vals=list(map(int,line.split()))
    if len(vals)==9:
        return vals
    if len(vals) not in [24,29] or not vals[2]:
        raise SystemExit("Malformed order projection")
    account,seq,key_a,key_s,p,g,owner,d,expiry,flags=vals[9:19]
    index=int.from_bytes(hash256(word(0x6f,2)+word(key_a,20)+word(key_s,4)),"big")
    book=directory(vals[19:24])
    extra=directory(vals[24:]) if len(vals)==29 else [0,0]
    return vals[:9]+[account,seq,index,p,g,owner,d,expiry,flags,vals[22]]+book+extra

def observations(rows,outputs):
    counts=Counter()
    codes=Counter()
    tick=Counter()
    primary=Counter()
    placed=hybrids=crosses=overflow=charges=different=0
    for row,line in zip(rows,outputs):
        counts[GROUPS[row[0]]]+=1
        vals=list(map(int,line.split()))
        rc,sb,put,op,rounded,flow,p,g,charge=vals[:9]
        codes[str(rc)]+=1
        primary["main" if sb else "cancel"]+=1
        tick[["no_rate","multiply","divide","unchanged"][op]]+=1
        crosses+=flow
        charges+=charge!=-2
        overflow+=charge==-1
        if charge!=-2:
            exact=(row[17]*row[22]+999999999)//10**9
            if charge!=(exact if exact<2**63 else -1):
                raise SystemExit("MPT threshold mismatch")
        if put:
            if rc or not sb or not flow or len(vals)!=23:
                raise SystemExit("Unexpected placement")
            placed+=1
            book,extra=vals[19],vals[21]
            if extra:
                hybrids+=1
                different+=(book%2**64!=extra%2**64)
            if vals[18]!=book%2**64 or ((vals[17]&4)!=0)!=bool(extra):
                raise SystemExit("Invalid book or hybrid coordinate")
    return {"cases":len(rows),"groups":dict(counts),"status":dict(codes),
            "sandbox":dict(primary),"rounding":dict(tick),"flow_calls":crosses,
            "placed":placed,"hybrid_orders":hybrids,"different_open_rates":different,
            "independent_charge_checks":charges,"overflows":overflow}

EXPECTED = {
  "cases": 2944,
  "cases_sha256": "ac9a90e5f074c36d77757216f6ae7d14bcf6b01a36b9d318b9b38da3a95840b8",
  "control_disagreements": {
    "book_page": 1299,
    "fee_boundary": 48,
    "fee_floor": 272,
    "hybrid_rate": 120,
    "immediate_branch": 132,
    "kill_branch": 196,
    "reserve": 2,
    "rollback": 8,
    "round_down": 366,
    "sell_flag": 425,
    "skip_zero": 48
  },
  "different_open_rates": 120,
  "flow_calls": 2818,
  "groups": {
    "directories": 108,
    "early": 40,
    "fee": 624,
    "flags": 1024,
    "flow": 210,
    "hybrid": 224,
    "reserve": 24,
    "tick": 690
  },
  "hybrid_orders": 264,
  "independent_charge_checks": 896,
  "overflows": 240,
  "placed": 1307,
  "results_sha256": "d59ff8a7ce765fa2cea2226304054bd565f3aae921b1c266db67646a065022f9",
  "rounding": {
    "divide": 181,
    "multiply": 181,
    "no_rate": 2518,
    "unchanged": 64
  },
  "sandbox": {
    "cancel": 490,
    "main": 2454
  },
  "status": {
    "-192": 26,
    "-195": 6,
    "-395": 21,
    "0": 2127,
    "105": 30,
    "121": 106,
    "123": 2,
    "134": 42,
    "144": 44,
    "148": 58,
    "150": 482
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
        return "".join(" ".join(map(str,coordinates(line)))+"\n" for line in result.splitlines()).encode("ascii")

    formal = subprocess.check_output(
        [args.lean,"--trust=0","-DwarningAsError=true","--run",
         str(HERE / "PlacementFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("placement"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("round_down","mantissa += kMod[digits] - 1;","mantissa += 0;"),
        ("skip_zero","mptV2 && uRate == 0;","false;"),
        ("fee_boundary","if (r > std::numeric_limits<MPTAmount::value_type>::max())",
         "if (r >= std::numeric_limits<MPTAmount::value_type>::max())"),
        ("fee_floor","if (!neg && roundUp)","if (false)"),
        ("kill_branch","if (bFillOrKill)","if (false)"),
        ("immediate_branch","if (bImmediateOrCancel)","if (false)"),
        ("reserve","if (preFeeBalance_ < reserve)","if (preFeeBalance_ <= reserve)"),
        ("hybrid_rate","enabled(fixCleanup3_2_0)","enabled(featureMPTokensV2)"),
        ("book_page","setFieldU64(sfBookNode, *bookNode);\n    if (expiration)",
         "setFieldU64(sfBookNode, *ownerNode);\n    if (expiration)"),
        ("sell_flag","sleOffer->setFlag(lsfSell);","sleOffer->setFlag(lsfPassive);"),
        ("rollback","return {tefINTERNAL, false};","return {tefINTERNAL, true};")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-placement-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



