"""Verify OracleSet and OracleDelete projections against Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler with C++20 calendar types.
Only temporary build products are written. See ../OracleNative.md.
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
    "set": ("src/libxrpl/tx/transactors/oracle/OracleSet.cpp",
            "192f76e8b04ef7f589290f428432eda37737e7e2087370c0834ee2b3f4f32c5b",35,344),
    "delete": ("src/libxrpl/tx/transactors/oracle/OracleDelete.cpp",
               "17ee239787eb66c3b47f866f66ca6c5d76fd3201ee03efe06bdf40c0be996843",21,88),
    "reserve": ("include/xrpl/ledger/helpers/OracleHelpers.h",
                "348b7b5389c515c75572db145b2ea94c73f128ea1788bdd2c61f146ac4817910",12,29),
    "limits": ("include/xrpl/protocol/Protocol.h",
               "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf",441,470),
    "epoch": ("include/xrpl/basics/chrono.h",
              "d81531bafbcb8b0bfcae52b447c38b4c09c9e8cb1b3c8fc241f2c916e4481eef",35,38),
    "ter": ("include/xrpl/protocol/TER.h",
            "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879",22,383),
}

def pinned_code(args):
    if args.release is not None:
        raw = {k: (args.release / path).read_bytes() for k,(path,_,_,_) in PINS.items()}
    else:
        raw = {}
        with tarfile.open(args.archive, mode="r:gz") as archive:
            for k,(path,_,_,_) in PINS.items():
                member = archive.getmember(path)
                if not member.isfile():
                    raise SystemExit("Expected a regular source file")
                raw[k] = archive.extractfile(member).read()
    for k,(name,digest,_,_) in PINS.items():
        if hashlib.sha256(raw[k]).hexdigest() != digest:
            raise SystemExit(f"Unexpected pinned source {name}")
    adapter = (HERE / "oracle.cpp.in").read_text(encoding="utf-8")
    for key,(_,_,start,end) in PINS.items():
        text = "".join(raw[key].decode().splitlines(keepends=True)[start-1:end])
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

def cases():
    """Serialize reproducible numeric contexts. The two runners decode them independently."""
    samples = set()
    epoch = 946684800
    now = epoch + 1000
    max32 = 2**32 - 1
    max64 = 2**64 - 1
    # Currency numbers are synthetic ordered identities. Include equal bases,
    # reversed pairs and values on both sides of the signed 64-bit boundary.
    keys = [(9,1),(2,7),(2,5),(1,9),(0,6),(6,0),(max64,1),
            (0,max64),(2,2**63),(2,3),(6,7),(7,6)]
    def pair(i, price, scale):
        return (*keys[i], int(price is not None), price or 0, scale)
    def aged(n):
        return [pair(i, 20+i, 1+i) if i != 3 else pair(i, None, 0) for i in range(n)]
    def priced(n):
        return [pair(i,[0,max64,43][i%3],[0,1,20][i%3]) for i in reversed(range(n))]
    def body(time,provider,uri,asset,series):
        return (time,provider,uri,asset,len(series),*itertools.chain.from_iterable(series))

    # 0 denotes an omitted field for tagged byte arrays. Nonzero code 1000*b+n
    # denotes a string of length n filled with byte b. Pages and stored document
    # IDs use 0 for omission, otherwise the value plus one. Prices use a flag.
    def case(data=(), old=None, *, erase=0, doc=42, key=1, order=1, acct=1, close=1000,
             balance=200,page=12,removed=1,time=now,provider=1003,uri=0,asset=3002,
             owner=7,stored=0,oldtime=now-1,olduri=2004,oldpage=27):
        tx = body(time,provider,uri,asset,data) if not erase else (0,)*5
        prev = (0,) if old is None else (
            1,owner,stored,oldpage,*body(oldtime,1003,olduri,3002,old))
        samples.add((erase,7,doc,key,order,acct,close,balance,page,removed,*tx,*prev))

    bits = [0,1]
    # Empty, oversized and missing metadata. Equal-length unequal byte strings.
    for old,n,provider,uri,asset in itertools.product(
            [None,aged(2)],[0,1,10,11],[0,1000,1001,1003,2003,1256,1257],
            [0,2000,2001,2256,2257],[0,3000,3001,3002,4002,3016,3017]):
        case(priced(n),old,provider=provider,uri=uri,asset=asset)
    # Inclusive window endpoints, epoch underflow guard, and monotonic updates.
    for close in [0,299,300,301,1000,max32-epoch,max32]:
        for time in sorted({epoch-1,epoch,max32} | {
                epoch+close+d for d in [-301,-300,-299,-1,0,1,299,300,301]
                if epoch+close+d <= max32}):
            for acct in bits:
                case(priced(1),acct=acct,close=close,time=time)
                for prior in [time-1,time,min(time+1,max32)]:
                    case(priced(1),aged(1),acct=acct,close=close,time=time,oldtime=prior)
    # Duplicate keys across additions and removals, missing keys and scale limits.
    for old,price,other,scale in itertools.product(
            [None,aged(1),aged(5)],[None,0,max64],[None,0,max64],[0,1,20,21,255]):
        a = pair(0,price,scale)
        for data in [[a],[a,pair(0,other,1)],[a,pair(1,other,0)],
                     [a,pair(11,other,0)],[(1,1,*a[2:])]]:
            case(data,old)

    # Insertion, owner page zero, failed directory insertion and both amendments.
    for n,doc,key,order,page,balance in itertools.product(
            [1,2,5,6,10],[0,42,max32],bits,bits,[0,1,12],
            [149,150,151,159,160,161]):
        case(priced(n),doc=doc,key=key,order=order,page=page,balance=balance,uri=2005)

    # Each batch can delete, update, insert and leave earlier prices unmentioned.
    # Some batches exceed the final series size or delete the very last pair.
    for n in [1,2,4,5,6,9,10]:
        old = aged(n)
        edits = set()
        for drop,add,update in itertools.product(range(n+1),[0,1,2],bits):
            data = [pair(i,None,0) for i in range(drop)]
            if update and drop < n:
                data.append(pair(n-1,max64,0))
            data.extend(pair(n+j,0,20) for j in range(add))
            if 0 < len(data) <= 10:
                edits.add(tuple(reversed(data)))
        for data,key,stored,uri,balance in itertools.product(
                edits,bits,[0,43],[0,2005],[129,130,139,140,149,150,200]):
            case(data,old,key=key,stored=stored,uri=uri,balance=balance,
                 provider=0,asset=0,order=key,oldpage=max64)
    # Deletion has a separate check for owner identity. Include missing rows,
    # directory failure and both reserve classes on successful deletion.
    for n,acct,owner,removed,doc,stored,oldpage in itertools.product(
            [0,1,5,6,10],bits,[7,8],bits,[0,max32],bits,[0,max64]):
        case(old=aged(n) if n else None,erase=1,acct=acct,owner=owner,
             removed=removed,doc=doc,stored=stored*(doc+1),oldpage=oldpage)
    return sorted(samples)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from OracleApply."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    collect("OracleApply")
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
    """Independently check retained writes and reserve requests on successful rows."""
    totals, success, delta, asked = (Counter() for _ in range(4))
    phases = {name:Counter() for name in ["preflight","preclaim","apply"]}
    cleared = 0
    def reserve(series):
        return 2 if len(series) > 5 else 1
    def entries(row):
        return [row[i:i+5] for i in range(0,len(row),5)]
    for row, out in zip(rows,outputs):
        f,c,a,q,d,*state = map(int,out.split())
        offset = 15 + row[14]*5
        old = row[offset:]
        kind = "delete" if row[0] else "update" if old[0] else "create"
        totals[kind] += 1
        for name,code in zip(phases,[f,c,a]):
            if code != 999:
                phases[name][str(code)] += 1
        if q != 999:
            asked[str(q)] += 1
        if a != 0:
            if d or tuple(state) != old:
                raise SystemExit("Unexpected retained effects after failure")
            continue
        success[kind] += 1
        delta[str(d)] += 1
        before = entries(old[9:])
        batch = entries(row[15:offset])
        if kind == "delete":
            if d != -reserve(before) or state != [0] or q != 999:
                raise SystemExit("Incorrect deletion effects")
            continue
        # Compare successful series with an independent dictionary projection.
        after = entries(tuple(state[9:]))
        if kind == "create":
            expected = sorted(batch) if row[4] else batch
            adjustment = reserve(expected)
        else:
            touched = {e[:2] for e in batch}
            prior = {e[:2]:e[:2]+(0,0,0) for e in before if e[:2] not in touched}
            cleared += sum(1 for e in before if e[:2] not in touched and e[2])
            prior.update({e[:2]:e for e in batch if e[2]})
            expected = sorted(prior.values())
            adjustment = reserve(expected) - reserve(before)
        if state[0] != 1 or state[8] != len(expected) or after != expected:
            raise SystemExit("Unexpected final series")
        if q != adjustment or d != adjustment:
            raise SystemExit("Incorrect set reserve or owner adjustment")
    return {"cases":len(rows), "by_kind":dict(totals), "success":dict(success),
            "phase_status":{k:dict(v) for k,v in phases.items()},
            "owner_delta":dict(delta), "reserve_queries":dict(asked),
            "unmentioned_prices_cleared":cleared}


EXPECTED = {
    "by_kind": {
        "create": 2349,
        "delete": 264,
        "update": 14441
    },
    "cases": 17054,
    "cases_sha256": "be27c14a8a07e4747241d80c344757c8566f146518727cc7bfa7d00f94d4f76a",
    "control_disagreements": {
        "deletion": 16,
        "order": 168,
        "reserve": 2942,
        "retain": 7328,
        "time": 8
    },
    "owner_delta": {
        "0": 4440,
        "1": 613,
        "2": 144,
        "-1": 3376,
        "-2": 16
    },
    "phase_status": {
        "apply": {
            "0": 8589,
            "121": 228,
            "-195": 32
        },
        "preclaim": {
            "0": 8849,
            "140": 4,
            "141": 4516,
            "144": 118,
            "188": 141,
            "189": 27,
            "190": 395,
            "191": 448,
            "-299": 519,
            "-96": 377
        },
        "preflight": {
            "0": 15394,
            "-252": 490,
            "-253": 490,
            "-299": 680
        }
    },
    "reserve_queries": {
        "0": 7680,
        "1": 1221,
        "2": 480,
        "-1": 3920
    },
    "results_sha256": "7101bf4726e11e4e8214ca844e25dc292fe5ce73dec00da50ec98a468e869125",
    "success": {
        "create": 605,
        "delete": 32,
        "update": 7952
    },
    "unmentioned_prices_cleared": 20579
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
         str(HERE / "OracleFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("oracle"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("time","lastUpdateTimeEpoch < (closeTime -","lastUpdateTimeEpoch <= (closeTime -"),
        ("reserve","priceDataSeries.size() >","priceDataSeries.size() >="),
        ("order","!ctx_.view().rules().enabled(fixPriceOracleOrder)",
         "ctx_.view().rules().enabled(fixPriceOracleOrder)"),
        ("retain","pairs.emplace(tokenPairKey(entry), std::move(priceData));",
         "pairs.emplace(tokenPairKey(entry), entry);"),
        ("deletion","decreaseOwnerCountForObject(view, sleOwner, sle, count, j);",
         "decreaseOwnerCountForObject(view, sleOwner, sle, 1, j);")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-oracle-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()

