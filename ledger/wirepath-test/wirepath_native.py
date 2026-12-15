"""Offline path field comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../WirePathNative.md.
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
    "paths": ("src/libxrpl/protocol/STPathSet.cpp",
        "79c2d765ac16b70c2db387b6cea990e156a9a8c4c9ed4bb9d8b7a31dfd83c972"),
    "header": ("include/xrpl/protocol/STPathSet.h",
        "8c130f138ef88d3f3c65fe4d34513138bb02350c2c922ed6a06beeab6edc56c5"),
    "serial": ("src/libxrpl/protocol/Serializer.cpp",
        "f115ea79a9bb1c74f7b08abb465179fa49888da4f16f5cf2806b8874ad2a776d"),
    "iter": ("include/xrpl/protocol/Serializer.h",
        "97c56f3b8f171200bf69f5698bdd7637197d5164caf29ffac86b09d14cbb6670"),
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
        "element":cut("header",24,121)+cut("header",384,405)+cut("header",427,511),
        "paths":cut("paths",108,167)+cut("paths",262,297),
        "get":cut("iter",530,532)+cut("iter",540,550), "add":cut("iter",200,205),
        "serial":cut("serial",98,104)+cut("serial",145,151)+cut("serial",372,382)
                 +cut("iter",595,611),
    }
    adapter = (HERE / "wirepath.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS = ["tags","truncated","elements","paths","boundary"]


def cases():
    rows=set()
    def put(group,bs):rows.add((group,len(bs),*bs))
    def raw(n,key):
        if key==0:return bytes(n)
        if key==1:return (1).to_bytes(n,"big")
        if key==2:return bytes([255])*n
        return bytes((key*7+j*53)%256 for j in range(n))
    def element(tag,a,v,i):
        return (bytes([tag])+(raw(20,a) if tag&1 else b"")+
                (raw(20,v) if tag&16 else b"")+(raw(24,v) if tag&64 else b"")+
                (raw(20,i) if tag&32 else b""))
    end=bytes([0])
    sep=bytes([255])
    tags=[1,16,17,32,33,48,49,64,65,96,97]
    for t in range(256):
        put(0,element(t,3,4,5)+end)
    for t in tags:
        for a,v,i in itertools.product(range(4),repeat=3):
            put(2,element(t,a,v,i)+end)
        for node in [element(t,0,0,0),element(t,3,4,5)]:
            seq=node+end
            for n in range(len(seq)):
                put(1,seq[:n])
    for a,b,split,tail,empty in itertools.product(tags,tags,[b"",sep],[b"",b"abc"],[False,True]):
        x=element(a,0 if empty else 7,1,10)
        y=element(b,5,2,0 if empty else 3)
        put(3,x+split+y+end+tail)
    for t in tags:
        x=element(t,3,4,5)
        for n in [0,1,2,3,8]:
            for route in [x*n,sep.join([x]*n)]:
                for pattern in [route,sep+route,route+sep,route+sep+sep+x]:
                    put(4,pattern+end)
    return sorted(rows)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the path field fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["PathField"]:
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
    accepted=Counter()
    events=Counter()
    for row,line in zip(rows,outputs):
        group=GROUPS[row[0]]
        groups[group]+=1
        out=list(map(int,line.split()))
        accepted[group]+=out[0]
        if out==[0]:continue
        ok,n,remain,paths=out[:4]
        if ok!=1 or n+remain!=row[1]:
            raise SystemExit("Incorrect path field length")
        pos=4
        for _ in range(paths):
            size=out[pos]
            if not size:raise SystemExit("Empty accepted path")
            events["nodes"]+=size
            events["zero_tag"]+=out[pos+1:pos+1+size].count(0)
            pos+=1+size
        normalized=out[pos+1:pos+1+out[pos]]
        if tuple(out[pos+1+out[pos]:])!=row[2+n:]:
            raise SystemExit("Suffix mismatch")
        events["normalized"]+=tuple(normalized)!=row[2:2+n]
        events["trailing"]+=bool(remain)
        events["multi"]+=paths>1
    return {"cases":len(rows),"groups":dict(groups),"accepted":dict(accepted),"events":dict(events)}


EXPECTED = {
  "accepted": {
    "boundary": 77,
    "elements": 224,
    "paths": 868,
    "tags": 11,
    "truncated": 0
  },
  "cases": 2513,
  "cases_sha256": "eef8a60eb5dfd406be68ab5c29b3d6409d9a602dd1e24e5e2e61a25c50d1d943",
  "control_disagreements": {
    "account": 853,
    "boundary": 621,
    "currency": 644,
    "empty": 245,
    "force": 25,
    "invalid": 180,
    "issuer": 853,
    "mixed": 4,
    "mpt": 644,
    "separator": 467,
    "terminator": 1180,
    "width": 1173
  },
  "events": {
    "multi": 467,
    "nodes": 2268,
    "normalized": 465,
    "trailing": 434,
    "zero_tag": 91
  },
  "groups": {
    "boundary": 321,
    "elements": 224,
    "paths": 868,
    "tags": 256,
    "truncated": 844
  },
  "results_sha256": "2710b8c0ee7de6ebeb8d3eef89937edaa2eda1cc42532ac80397e2922de6d027"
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
         str(HERE / "WirePathFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("wirepath"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("empty","if (path.empty())","if (false)"),
        ("boundary","if (iType == STPathElement::TypeNone)","if (true)"),
        ("invalid","else if ((iType & ~STPathElement::TypeAll) != 0)","else if (false)"),
        ("mixed","if (hasCurrency && hasMPT)","if (false)"),
        ("issuer","if (!isXRP(issuer))","if (true)"),
        ("account","if (!isOffer_)","if (true)"),
        ("force","if (forceAsset || !isXRP(assetID_))","if (!isXRP(assetID_))"),
        ("mpt","s.addBitString(speElement.getMPTID());","(void)0;"),
        ("currency","s.addBitString(speElement.getCurrency());","(void)0;"),
        ("width","return addRaw(v.data(), v.size());","return addRaw(v.data(), v.size()-1);"),
        ("separator","s.add8(STPathElement::TypeBoundary);","s.add8(0);"),
        ("terminator","s.add8(STPathElement::TypeNone);","s.add8(255);")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-wirepath-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



