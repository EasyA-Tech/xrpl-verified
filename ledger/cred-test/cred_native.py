"""Verify credential and permissioned-domain projections against Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler with std::expected and std::ranges.
Only temporary build products are written. See ../CredNative.md.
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
    "create": ("src/libxrpl/tx/transactors/credentials/CredentialCreate.cpp",
               "bf460f2dcc43de47b308ef0386671cef126e4bf45e3f0a007a0ca9d7c44ca093"),
    "accept": ("src/libxrpl/tx/transactors/credentials/CredentialAccept.cpp",
               "c532895d1f73c98ffcd67656a46e62cf6fc098cd5ccf9724faf5f89950774293"),
    "delete": ("src/libxrpl/tx/transactors/credentials/CredentialDelete.cpp",
               "7dc34f84a5e60e6de94f002fef0c2b8e7f79665c0aca5fac8a0ea5aa24bd1d79"),
    "set": ("src/libxrpl/tx/transactors/permissioned_domain/PermissionedDomainSet.cpp",
            "cbf03d47a59153a8b1e84aa76b4b74c632c8db54d1cddf911535c8075b0affbd"),
    "erase": ("src/libxrpl/tx/transactors/permissioned_domain/PermissionedDomainDelete.cpp",
              "1d4e2cacf0323d11af9147e7654ba2bed0c9c6dfbe386fed2f4ac00c8b43ba25"),
    "helpers": ("src/libxrpl/ledger/helpers/CredentialHelpers.cpp",
                "08c80675d80851b1e87b38e06888cc0eb61d09ea6f4f12af7d880bbd34c0c7b6"),
    "flags": ("include/xrpl/protocol/TxFlags.h",
              "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "accepted": ("include/xrpl/protocol/LedgerFormats.h",
                 "7caad8a1d9906aa4ca39e0430ab19c4ff5745f557d9a37252c2efb70431429bf"),
    "limits": ("include/xrpl/protocol/Protocol.h",
               "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
    "slice": ("include/xrpl/basics/Slice.h",
              "0b8b2af39e6fab2ef8773934a2e5c8569937cefb0ee806cc1fdd454270fa3b76"),
    "tx": ("src/libxrpl/protocol/STTx.cpp",
           "08a3ef2d0bfd12bd4a507cbf4691f43766cf194ccc8e1e18002bb35b10feecaa"),
    "ter": ("include/xrpl/protocol/TER.h",
            "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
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
    accepted = re.search(r"LSF_FLAG\(lsfAccepted,\s*(0x[0-9a-fA-F]+)\)",cut("accepted",199,199))
    if not accepted:
        raise SystemExit("Missing credential acceptance flag")
    parts = {
        "create":cut("create",43,186), "accept":cut("accept",25,137),
        "delete":cut("delete",21,95), "set":cut("set",26,139), "erase":cut("erase",17,74),
        "expiry":cut("helpers",38,45), "remove":cut("helpers",77,129),
        "arrays":cut("helpers",276,331), "seq":cut("tx",203,218),
        "limits":cut("limits",271,290), "slice":cut("slice",27,216),
        "flags":cut("flags",40,46), "accepted":"constexpr U32 lsfAccepted = " + accepted[1] + ";",
        "ter":cut("ter",22,383), "success":cut("ter",685,690)
    }
    adapter = (HERE / "cred.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

def cases():
    samples = set()
    bits = [0,1]
    expiry = [None,0,99,100,101,2**32-1]
    state = [0,1,2]  # missing, pending, accepted
    def opt(n):
        return 0 if n is None else n+1

    # Parent close time 100. Old pages 7 and 9. Zero sponsor means none.
    def cred(mode,account,subject=None,issuer=None,length=3,uri=None,end=None,old=0,
             prior=0,flags=1,fix33=1,sfound=1,ifound=1,pseudo=0,sponsor_code=0,
             reserve=0,sponsor=0,page_i=12,page_s=13,remove_i=1,remove_s=1):
        s = account if subject is None else subject
        i = account if issuer is None else issuer
        if s == i and sfound != ifound:
            return
        if not old:
            prior = 0
        samples.add((mode,account,opt(subject),opt(issuer),length,opt(uri),opt(end),old,
                     prior,flags,fix33,sfound,ifound,pseudo,sponsor_code,reserve,sponsor,
                     opt(page_i),opt(page_s),remove_i,remove_s))

    for s,n,u,fix in itertools.product(
            [0,10,20],[0,1,63,64,65],[None,0,1,255,256,257],bits):
        cred("C",10,s,length=n,uri=u,flags=fix)
    for s,old,found,pseudo,fix in itertools.product([10,20],state,bits,bits,bits):
        cred("C",10,s,old=old,sfound=found,ifound=found if s==10 else 1,
             pseudo=pseudo,fix33=fix)
    # The second directory can fail after the first owner count was staged.
    for s,e,found,code,reserve,sponsor,p1,p2 in itertools.product(
            [10,20],expiry,bits,[0,139],[0,141],[0,30],[None,0,33],[None,0,35]):
        cred("C",10,s,uri=4,end=e,ifound=found,sponsor_code=code,reserve=reserve,
             sponsor=sponsor,page_i=p1,page_s=p2)

    for i,n,fix,old in itertools.product([0,10,20],[0,1,64,65],bits,state):
        cred("A",20,issuer=i,length=n,flags=fix,old=old)
    for i,e,old,sfound,ifound,prior,sponsor,code,reserve in itertools.product(
            [10,20],expiry,state,bits,bits,[0,30],[0,30,40],[0,139],[0,141]):
        cred("A",20,issuer=i,end=e,old=old,prior=prior,sponsor=sponsor,
             sponsor_code=code,reserve=reserve,sfound=sfound,ifound=ifound)
    for i,e,prior,ri,rs in itertools.product([10,20],expiry,[0,30],bits,bits):
        cred("A",20,issuer=i,end=e,old=1,prior=prior,remove_i=ri,remove_s=rs)

    for s,i,n,fix in itertools.product([None,0,10,20],[None,0,10,20],[0,1,64,65],bits):
        cred("D",10,s,i,length=n,flags=fix,old=1)
    for a,(s,i),e,old,prior,sfound,ifound,ri,rs in itertools.product(
            [10,20,50],[(20,10),(10,10),(None,10),(20,None),(None,None)],
            expiry,state,[0,30],bits,bits,bits,bits):
        cred("D",a,s,i,end=e,old=old,prior=prior,sfound=sfound,ifound=ifound,
             remove_i=ri,remove_s=rs)

    # Account 7 owns the request. Domain identifier is opaque in existing-row tests.
    def domain(items,mode="S",seq=8,ticket=None,id_=None,owner=0,fix=1,feature=1,
               found=1,missing=0,balance=150,page=11,removed=1,constant=0,sponsor=0):
        pairs = tuple(v for i,b in items for v in (i,len(b),*b))
        samples.add((mode,seq,opt(ticket),opt(id_),owner,fix,feature,found,missing,
                     balance,opt(page),removed,constant,sponsor,len(items),*pairs))
    # Equal issuers, unsigned bytes around 128, shared prefixes, duplicates.
    e = [(9,(0,)),(3,(255,)),(3,(127,)),(3,(128,)),(3,(127,0)),
         (1,(0,)),(1,(0,0)),(8,(8,)),(2,(7,)),(11,(9,)),(12,(1,))]
    arrays = [e[:n] for n in [0,1,2,9,10,11]]
    arrays.extend([e[:3]+[e[0]],[(0,(9,))],[(3,())],[(3,(7,)*64)],[(3,(7,)*65)],
                   [e[0],e[0],(0,())],[(0,()),e[0],e[0]]])
    for items,id_,feature,constant in itertools.product(arrays,[None,0,15],bits,bits):
        domain(items,id_=id_,owner=7 if id_ else 0,feature=feature,constant=constant)
    # Orders are deliberately permuted before reaching makeSorted.
    for items in itertools.permutations(e[:5]):
        for owner in [0,7]:
            domain(items,id_=15 if owner else None,owner=owner,sponsor=30 if owner else 0)
    for (seq,ticket),fix,balance,page,n in itertools.product(
            [(8,None),(0,23),(0,None),(8,23),(0,2**32-1)],bits,
            [149,150,151],[None,0,31],[1,5,10]):
        domain(e[:n],seq=seq,ticket=ticket,fix=fix,balance=balance,page=page)
    for id_,owner,found,missing,sponsor,balance,feature in itertools.product(
            [None,15],[0,7,8],bits,[0,1,9,44],[0,30],[149,150],bits):
        if id_ is None and owner:
            continue
        domain(e[:10],id_=id_,owner=owner,found=found,missing=missing,
               sponsor=sponsor if owner else 0,balance=balance,feature=feature)
    for id_,owner,sponsor,removed in itertools.product([0,15],[0,7,8],[0,30],bits):
        domain([],"X",id_=id_,owner=owner,sponsor=sponsor,removed=removed)
    return sorted(samples)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the credential fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["CredActions","CredDomain"]:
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
    names = {"C":"create","A":"accept","D":"delete","S":"domain_set","X":"domain_delete"}
    counts = Counter()
    phases = {k:{p:Counter() for p in ["preflight","preclaim","apply"]} for k in names.values()}
    charged = released = expired = transferred = 0
    domain_deltas = Counter()
    def pairs(xs):
        result = []
        count,*xs = xs
        for _ in range(count):
            i,n,*xs = xs
            result.append((i,tuple(xs[:n])))
            xs = xs[n:]
        if xs:
            raise SystemExit("Bad accepted credential array framing")
        return result
    for row,line in zip(rows,outputs):
        mode = row[0]
        name = names[mode]
        counts[name] += 1
        marker,f,c,a,*data = map(int,line.split())
        for phase,code in zip(["preflight","preclaim","apply"],[f,c,a]):
            if code != 999:
                phases[name][phase][str(code)] += 1
        if mode in {"C","A","D"}:
            rel,source,add,dest,*after = data
            released += int(bool(rel))
            charged += int(bool(add))
            if mode == "A" and a == 148:
                if not rel or add or after != [0]:
                    raise SystemExit("Unexpected expiry cleanup")
                expired += 1
            elif mode == "A" and a == 0:
                if not rel or not add or after[7] != dest:
                    raise SystemExit("Unexpected issuer to subject transfer")
                transferred += int(source != dest)
            elif a != 0 and (add or rel):
                raise SystemExit("Unexpected retained unit changes on failure")
        else:
            delta,*after = data
            domain_deltas[str(delta)] += 1
            if a == 0 and mode == "S":
                if after[0] != 1 or pairs(after[5:]) != sorted(pairs(row[14:])):
                    raise SystemExit("Incorrect credential ordering")
            if a == 0 and mode == "X" and (delta != -1 or after != [0]):
                raise SystemExit("Incorrect domain removal")
            if a != 0 and delta:
                raise SystemExit("Unexpected retained domain unit change")
    return {"cases":len(rows),"by_kind":dict(counts),"phase_status":phases,
            "credential_units_charged":charged,"credential_units_released":released,
            "expired_accept_deleted":expired,"accept_changed_sponsor":transferred,
            "domain_owner_delta":dict(domain_deltas)}


EXPECTED = {
    "accept_changed_sponsor": 56,
    "by_kind": {
        "accept": 2304,
        "create": 1524,
        "delete": 5408,
        "domain_delete": 24,
        "domain_set": 854
    },
    "cases": 10114,
    "cases_sha256": "1a601b375f49d001ed93d1576f3f1cda70a8ee9bdc613ef224b9a8d63dba813e",
    "control_disagreements": {
        "create_time": 216,
        "credential_time": 152,
        "ordering": 344,
        "release": 384,
        "sequence": 48,
        "size": 290,
        "sponsor": 32
    },
    "credential_units_charged": 238,
    "credential_units_released": 488,
    "domain_owner_delta": {
        "0": 620,
        "1": 256,
        "-1": 2
    },
    "expired_accept_deleted": 28,
    "phase_status": {
        "accept": {
            "apply": {
                "0": 104,
                "139": 144,
                "141": 72,
                "148": 28,
                "-192": 144,
                "-195": 20
            },
            "preclaim": {
                "0": 512,
                "133": 1080,
                "140": 224,
                "149": 440
            },
            "preflight": {
                "0": 2256,
                "-268": 24,
                "-299": 24
            }
        },
        "create": {
            "apply": {
                "0": 134,
                "121": 64,
                "139": 288,
                "141": 144,
                "148": 432,
                "-192": 288
            },
            "preclaim": {
                "0": 1350,
                "138": 24,
                "149": 16,
                "196": 2
            },
            "preflight": {
                "0": 1392,
                "-299": 132
            }
        },
        "delete": {
            "apply": {
                "0": 356,
                "139": 516,
                "144": 1872,
                "-195": 936
            },
            "preclaim": {
                "0": 3680,
                "140": 912
            },
            "preflight": {
                "0": 4592,
                "-268": 56,
                "-299": 760
            }
        },
        "domain_delete": {
            "apply": {
                "0": 2,
                "-195": 2
            },
            "preclaim": {
                "0": 4,
                "139": 4,
                "140": 4
            },
            "preflight": {
                "0": 12,
                "-299": 12
            }
        },
        "domain_set": {
            "apply": {
                "0": 404,
                "121": 60,
                "141": 94
            },
            "preclaim": {
                "0": 558,
                "133": 48,
                "139": 16,
                "140": 8,
                "-192": 96
            },
            "preflight": {
                "0": 726,
                "-252": 12,
                "-253": 12,
                "-268": 24,
                "-299": 80
            }
        }
    },
    "results_sha256": "15e526e788dee5bbf2c7252a747a8ffa023b9aea66cd9ab61576ca03012c2e1e"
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
         str(HERE / "CredFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("cred"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("create_time","closeTime > *optExp","closeTime >= *optExp"),
        ("credential_time","return now > exp;","return now >= exp;"),
        ("sponsor","removeSponsorFromLedgerEntry(sleCred);","(void)sleCred;"),
        ("release","if (isOwner)","if (false && isOwner)"),
        ("sequence","fixEnabled ? ctx_.tx.getSeqProxy()","!fixEnabled ? ctx_.tx.getSeqProxy()"),
        ("size","credentials.size() > maxSize","credentials.size() >= maxSize"),
        ("ordering","lhs.data(), lhs.data() + lhs.size(), rhs.data(), rhs.data() + rhs.size()",
         "rhs.data(), rhs.data() + rhs.size(), lhs.data(), lhs.data() + lhs.size()")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-cred-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()

