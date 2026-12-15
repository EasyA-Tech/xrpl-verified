"""Verify unsupported Cosign proposal projections against Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler with std::expected and std::ranges.
Only temporary build products are written. See ../ProposalNative.md.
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
    "create": ("src/libxrpl/tx/transactors/proposal/TransactionProposalCreate.cpp",
               "25538c7b040dea71c337cdae983a57f2516ffb7cbae37ac8f72e3f46c693e9d8"),
    "cancel": ("src/libxrpl/tx/transactors/proposal/TransactionProposalCancel.cpp",
               "b4beba762013bdfe72bea93ad10081b4729c3042a4348b1be0aaeb29a0acdda1"),
    "helpers": ("src/libxrpl/ledger/helpers/ProposalHelpers.cpp",
                "8118255b3940b05ff7d065412f7b9e9a7b84c379e2026296999521cd977ca045"),
    "header": ("include/xrpl/ledger/helpers/ProposalHelpers.h",
               "0e58ac5fedaf153529cbe6d6c58a0bcf04e731c09a8372bba4dc14bccbaa8594"),
    "ter": ("include/xrpl/protocol/TER.h",
            "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "expired": ("src/libxrpl/ledger/View.cpp",
                "58224c1a781daaa71c4ee512f90c7bdfdcb58fb0fff9779dbd264d480e7bfaa8"),
    "expiryDecl": ("include/xrpl/ledger/View.h",
                   "4aced3250f6aa7ba5d0e7b5c4252c3ea498df64f158a11786b589c319c93b753"),
    "tx": ("src/libxrpl/protocol/STTx.cpp",
           "08a3ef2d0bfd12bd4a507cbf4691f43766cf194ccc8e1e18002bb35b10feecaa"),
    "flags": ("include/xrpl/protocol/TxFlags.h",
              "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "kinds": ("include/xrpl/protocol/detail/transactions.macro",
              "e20a6706c79a7e310cc07e8ea8e17b78ed06f6ca8cb6e2f17894d36566ec557b"),
    "features": ("include/xrpl/protocol/detail/features.macro",
                 "9c25be7d4fe2b1b5c052b75131ff7f3c83332d6963545992b5b0b48867490065"),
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
    if "Supported::No" not in cut("features",18,18) or "Cosign" not in cut("features",18,18):
        raise SystemExit("Unexpected Cosign feature declaration")
    # Project the six original transaction type constants from the registry.
    kinds = []
    for n in [875,1171,1186,1199,1209,1232]:
        m = re.match(r"TRANSACTION\((tt\w+),\s*(\d+),",cut("kinds",n,n))
        if not m:
            raise SystemExit("Missing transaction constant")
        kinds.append("constexpr TxType " + m[1] + " = " + m[2] + ";")
    parts = {
        "create":cut("create",34,342), "cancel":cut("cancel",21,99),
        "helpers":cut("helpers",32,192), "header":cut("header",18,83),
        "ter":cut("ter",22,383), "success":cut("ter",685,690),
        "expired":cut("expired",53,68), "expiryDecl":cut("expiryDecl",44,74),
        "pseudo":cut("tx",943,954), "seq":cut("tx",203,218),
        "flags":cut("flags",44,44), "kinds":"\n".join(kinds)
    }
    adapter = (HERE / "proposal.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

def cases():
    samples = set()
    bits = [0,1]
    # For optional integers the wire token is value+1, or zero for absence.
    # The delegate and sponsor use a bare nonzero account or zero for absence.
    def tx(kind=0,flags=None,inner=0,target=10,delegate=20,seq=0,ticket=42,
           last=None,pub=1,mask=0,tag=0):
        def opt(n):
            return 0 if n is None else n+1
        return (opt(kind),opt(flags),inner,target,delegate,seq,opt(ticket),opt(last),
                pub,mask,opt(tag))
    def create(t,owner=30,outer=None,exp=101,inspect=0,local=1,state=1,tlist=2,
               grant=0,funded=1,dlist=0,exists=1,duplicate=0,found=1,reserve=0,
               page=12,sponsor=0):
        samples.add(("C",owner,0 if outer is None else outer+1,exp,inspect,local,
                     state,tlist,grant,funded,dlist,exists,duplicate,found,reserve,
                     page,sponsor,*t))

    # Missing, empty and present public keys and all seven signature field masks.
    # Inputs with a missing type or failing local checks also exercise the helpers.
    for kind,pub,mask in itertools.product([0,71],range(3),range(128)):
        create(tx(kind=kind,pub=pub,mask=mask))
    for kind,flag,inner in itertools.product(
            [None,0,1,71,94,95,100,101,102,65535],
            [None,0,0x40000000,0x80000000,0xffffffff],
            [0,1,2,3,73,96,97,102,103,104]):
        create(tx(kind=kind,flags=flag,inner=inner))
    for owner,outer,seq,ticket in itertools.product(
            [10,30],[None,41,42],[0,1],[None,42]):
        create(tx(seq=seq,ticket=ticket),owner=owner,outer=outer)
    for exp,last,inspect,local,mask in itertools.product(
            [0,99,100,101,2**32-1],[None,199,200,201],range(4),bits,bits):
        create(tx(last=last,mask=mask),exp=exp,inspect=inspect,local=local)

    # tlist/dlist: absent, valid miss, valid hit, returned error, thrown exception.
    for owner,delegate,state,tlist,grant,funded,dlist,exists,duplicate in itertools.product(
            [10,20,30],[0,20],[0,1,2],range(5),[0,139],bits,range(5),bits,bits):
        create(tx(delegate=delegate),owner=owner,state=state,tlist=tlist,grant=grant,
               funded=funded,dlist=dlist,exists=exists,duplicate=duplicate)
    for kind,owner,found,reserve,page,sponsor in itertools.product(
            [0,71],[10,30],bits,[0,141,139],[0,1,42,2**32],[0,50]):
        create(tx(kind=kind,inner=2 if kind==71 else 0,mask=96,tag=7),
               owner=owner,found=found,reserve=reserve,page=page,sponsor=sponsor)

    # Parent close 100 and current ledger 200. Owner 40, target 10, delegate 20.
    for account,id_,present,exp,last,delegate,kind,sponsor in itertools.product(
            [10,20,30,40],[0,567],bits,[0,100,101,102],[None,199,200,201],
            [0,20],[0,71],[0,50]):
        samples.add(("X",account,id_,present,exp,1,1,1,1,sponsor,
                     *tx(kind=kind,delegate=delegate,last=last)))
    # Trigger helper failures separately, including a null argument to deleteProposal.
    for mode,present,right,exists,removed,found,kind,sponsor in itertools.product(
            ["X","D"],bits,bits,bits,bits,bits,[0,71],[0,50]):
        samples.add((mode,40,567,present,102,right,exists,removed,found,sponsor,*tx(kind=kind)))

    # P compares two typed payloads. The lookup binds to the stored (account,ticket).
    # Use small complete numeric fields for an independent serialization comparison.
    for present,pub,mask,variant in itertools.product(bits,range(3),range(128),[
            {},{"kind":1},{"target":11},{"ticket":43},{"flags":0},
            {"flags":0x80000000},{"delegate":0},{"delegate":30},{"tag":None},
            {"tag":2**32-1},{"last":200},{"last":2**32-1}]):
        samples.add(("P",present,*tx(),*tx(pub=pub,mask=mask,**variant)))
    return sorted(samples)


def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the proposal fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["ProposalApply","ProposalCancel","ProposalPayload"]:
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
    names = {"C":"create","X":"cancel","D":"delete_helper","P":"payload"}
    counts, changes = Counter(), Counter()
    phases = {k:{phase:Counter() for phase in ["preflight","preclaim","apply"]}
              for k in ["create","cancel"]}
    phases["delete_helper"] = {"apply":Counter()}
    same = consume = 0
    for row,line in zip(rows,outputs):
        mode = row[0]
        name = names[mode]
        counts[name] += 1
        values = list(map(int,line.split()))
        if mode == "P":
            match,allowed,n,*data = values
            left,right = data[:n],data[n+1:]
            if data[n] != len(right) or match != int(left == right):
                raise SystemExit("Unexpected signing payload result")
            if any(not 0 <= n <= 255 for n in left+right):
                raise SystemExit("Payload field outside byte range")
            same += match
            consume += allowed
            continue
        f,c,a = values[:3]
        for phase,code in zip(["preflight","preclaim","apply"],[f,c,a]):
            if code != 999:
                phases[name][phase][str(code)] += 1
        offset = 7 if mode == "C" else 4
        change,*result = values[offset:]
        changes[str(change)] += 1
        if a == 0:
            if mode == "C":
                if change != values[6] or result[0] != 1:
                    raise SystemExit("Inconsistent insertion")
            elif result != [0] or change not in [-5,-10]:
                raise SystemExit("Inconsistent erasure")
        elif change != 0:
            raise SystemExit("Unexpected owner adjustment on a failure")
    return {"cases":len(rows),"by_kind":dict(counts),"matching_payloads":same,
            "ticket_permitted":consume,"phase_status":phases,"owner_delta":dict(changes)}


EXPECTED = {
    "by_kind": {
        "cancel": 2168,
        "create": 8997,
        "delete_helper": 128,
        "payload": 9216
    },
    "cases": 20509,
    "cases_sha256": "b3f6f8500d6541bc48f8567c99d57b1fd576b538909ec483d80dd562163e300a",
    "control_disagreements": {
        "batch": 751,
        "create_end": 2,
        "delegate": 144,
        "key": 512,
        "terminal": 256
    },
    "matching_payloads": 768,
    "owner_delta": {
        "0": 10423,
        "5": 402,
        "10": 24,
        "-10": 222,
        "-5": 222
    },
    "phase_status": {
        "cancel": {
            "apply": {
                "0": 440,
                "144": 48,
                "-195": 12
            },
            "preclaim": {
                "0": 500,
                "139": 72,
                "140": 572
            },
            "preflight": {
                "0": 1144,
                "-299": 1024
            }
        },
        "create": {
            "apply": {
                "0": 426,
                "121": 8,
                "139": 32,
                "141": 32,
                "-192": 96
            },
            "preclaim": {
                "0": 594,
                "138": 2400,
                "139": 2896,
                "148": 12,
                "149": 292,
                "-180": 584,
                "-192": 80,
                "-195": 656
            },
            "preflight": {
                "0": 7514,
                "-263": 18,
                "-272": 775,
                "-277": 401,
                "-296": 64,
                "-298": 64,
                "-299": 161
            }
        },
        "delete_helper": {
            "apply": {
                "0": 4,
                "144": 112,
                "-195": 12
            }
        }
    },
    "results_sha256": "af98961228b0f739493e67de0571643e6c7ac56f96676f5a78961acefd0685e7",
    "ticket_permitted": 5760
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
         str(HERE / "ProposalFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("proposal"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("create_end","getFieldU32(sfLastLedgerSequence) <= ctx.view.seq()",
         "getFieldU32(sfLastLedgerSequence) < ctx.view.seq()"),
        ("terminal","view.seq() > proposedTx.getFieldU32(sfLastLedgerSequence)",
         "view.seq() >= proposedTx.getFieldU32(sfLastLedgerSequence)"),
        ("batch","kBatchProposalOwnerCount = 10","kBatchProposalOwnerCount = 5"),
        ("delegate","!*isSigner && proposedTx.isFieldPresent(sfDelegate)",
         "false && proposedTx.isFieldPresent(sfDelegate)"),
        ("key","copy.setFieldVL(sfSigningPubKey, Slice{});","(void)copy;")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-proposal-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()

