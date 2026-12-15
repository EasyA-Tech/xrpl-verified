"""Compare directory chains in Lean 4.19.0 against the pinned ApplyView methods.

Use Python 3.10+ and a C++23 compiler. All generated build products live in
a temporary directory. See ../DirectoryNative.md.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
import re
import shutil
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "view": ("src/libxrpl/ledger/ApplyView.cpp",
             "033a39858b19025e73564d18ed6ed49361238f216686edc847bc966159316b56"),
    "header": ("include/xrpl/ledger/ApplyView.h",
               "5456e01fe365c5c11a2f94bf13ec0152a1c66dffadaf298c6169df61702495c2"),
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
    parts = {
        "limits": cut("protocol",61,68),
        "wrappers": cut("header",352,370) + cut("header",392,399),
        "methods": cut("view",25,393),
    }
    adapter = (HERE / "directory.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

HIGH = 2**64 - 1
LEGACY = 262144

def pack(state, ops):
    row = [len(state)]
    for p, entries in state:
        row.extend((p,len(entries),*entries))
    for op in ops:
        row.extend(op)
    return row


def cases():
    samples = set()
    def case(s,*ops):
        samples.add((s,ops))

    def add(book, fixed, key):
        return (book,fixed,0,key)

    def remove(p, keep, key):
        return (2,keep,p,key)

    clear = (3,0,0,0)
    bits = (0,1)
    def values(n):
        # Deliberately descending to exercise the sort for owner pages.
        return tuple(2*i for i in range(n,0,-1))

    def singles(s):
        case(s,clear)
        for book in bits:
            for fixed in bits:
                for key in (0,1,2,17,32,63,64,HIGH):
                    case(s,add(book,fixed,key))
        for keep in bits:
            for p, entries in s:
                for key in set((0,1,2,HIGH,*entries)):
                    case(s,remove(p,keep,key))
            for p in (0,7,HIGH):
                case(s,remove(p,keep,2))

    singles(())
    for n in range(33):
        singles(((0,values(n)),))
    # Include the two sides of the old allocation cap and unsigned wrap.
    for page in (1,7,LEGACY-2,LEGACY-1,LEGACY,HIGH-1,HIGH):
        for n in (1,2,3,31,32):
            for root in ((),(100,),(101,100)):
                singles(((0,root),(page,values(n))))
    for root in ((),(100,),(101,100)):
        for middle in ((90,),(90,91)):
            for n in (1,2,31,32):
                singles(((0,root),(3,(80,)),(7,middle),(12,values(n))))
    for book in bits:
        for fixed in bits:
            for keep in bits:
                # Grow three pages, erase the middle page and tail, then empty root.
                fill = [add(book,fixed,i) for i in range(65,0,-1)]
                mid = [remove(1,keep,i) for i in range(2,34)]
                root = [remove(0,keep,i) for i in range(34,66)]
                tail = [remove(2,keep,1)]
                case((),*fill,*mid,*tail,*root,clear)
                case((),*fill,*root,*mid,*tail,clear)
                # Tail ID reuse, removal misses and a change of the limit rule.
                for page in (3,LEGACY-2,LEGACY-1,HIGH-1):
                    s = ((0,()),(page,values(32)))
                    case(s,add(book,fixed,99),remove(page+1,keep,98),
                         remove(page+1,keep,99),add(book,1-fixed,101),
                         remove(page,keep,2),add(book,fixed,103),clear)
    return sorted(samples)


def observations(cases, outputs):
    counts = Counter()
    size = 0
    for (s,ops),line in zip(cases,outputs,strict=True):
        cells = iter(map(int,line.split()))
        for op,flag,p,i in ops:
            size += 1
            status,page,n = next(cells),next(cells),next(cells)
            rows,links = [],[]
            for _ in range(n):
                node,prev,nxt,length = (next(cells) for _ in range(4))
                entries = tuple(next(cells) for _ in range(length))
                rows.append((node,entries))
                links.append((prev,nxt))
            t = tuple(rows)
            ids = [node for node,_ in rows]
            if ids and (ids[0] != 0 or sorted(set(ids)) != ids or ids[-1] > HIGH):
                raise SystemExit("Unexpected page identifiers")
            for k,(node,entries) in enumerate(rows):
                if not entries and node or len(entries) > 32 or len(set(entries)) != len(entries):
                    raise SystemExit("Unexpected page occupancy")
                if links[k] != (ids[k-1],ids[(k+1)%n]):
                    raise SystemExit("Nonreciprocal or out-of-order links")
            if status != 1 and s != t:
                raise SystemExit("Rejected operation changed directory")
            if op < 2:
                mode = ("owner", "book")[op]
                result = ("full","added","duplicate")[status]
                if status == 1:
                    if not s:
                        result = "created_root"
                    elif len(t) != len(s):
                        result = "created_child"
                    if i not in dict(t)[page]:
                        raise SystemExit("Index absent from allocated page")
            elif op == 2:
                mode = "remove"
                result = ("miss" if not status else "deleted_root" if not t
                          else "unlinked" if len(t)<len(s) else "retained_pages")
            else:
                mode = "empty"
                result = "false" if not status else "retained" if t else "erased"
            counts[mode+"_"+result] += 1
            s = t
        if next(cells,None) is not None:
            raise SystemExit("Unexpected output fields")
    return {"traces":len(cases),"multi_step":sum(len(ops)>1 for s,ops in cases),
            "operations":size,"outcomes":dict(counts)}



def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the directory fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    collect("DirectoryChain")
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



EXPECTED = {
  "cases_sha256": "9c0063b69c2be4f9be4326a2c5af516f94fc050ad2518301bbc6093ce3150aae",
  "control_disagreements": {
    "capacity": 896,
    "empty_return": 9,
    "growth_link": 624,
    "legacy": 48,
    "order": 2992,
    "retention": 2,
    "unlink": 119,
    "word": 48
  },
  "multi_step": 48,
  "operations": 15759,
  "outcomes": {
    "book_added": 2304,
    "book_created_child": 368,
    "book_created_root": 24,
    "book_duplicate": 352,
    "book_full": 128,
    "empty_erased": 9,
    "empty_false": 170,
    "empty_retained": 32,
    "owner_added": 2304,
    "owner_created_child": 368,
    "owner_created_root": 24,
    "owner_duplicate": 352,
    "owner_full": 128,
    "remove_deleted_root": 16,
    "remove_miss": 2976,
    "remove_retained_pages": 6033,
    "remove_unlinked": 171
  },
  "results_sha256": "78b79951b1ba4b57a25912e6086cce0039fc18c17be237163351d934f8d2cf63",
  "traces": 13487
}


def run(args, tmp):
    inputs_by_case = cases()
    rows = [pack(s,ops) for s,ops in inputs_by_case]
    payload = "".join(" ".join(map(str,row)) + "\n" for row in rows).encode("ascii")
    source = pinned_code(args)
    inputs = tmp / "cases.txt"
    inputs.write_bytes(payload)
    version = subprocess.check_output([args.lean,"--version"],text=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Expected Lean 4.19.0")
    path = args.lean_path or build_model(args.lean, args.proof_dir.resolve(), tmp)
    env = dict(os.environ,TMPDIR=str(tmp),LEAN_PATH=path)

    def native(stem, body, opt="-O2", data=payload, count=len(rows)):
        cpp = tmp / (stem + ".cpp")
        binary = tmp / stem
        cpp.write_text(body,encoding="utf-8")
        subprocess.run([args.cxx,"-std=c++23",opt,str(cpp),"-o",str(binary)],env=env,check=True)
        result = subprocess.check_output([str(binary)],env=env,input=data)
        if len(result.splitlines()) != count:
            raise SystemExit(f"{stem}: wrong result count")
        return result

    formal = subprocess.check_output(
        [args.lean,"--trust=0","-DwarningAsError=true","--run",
         str(HERE / "DirectoryFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("directory"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(inputs_by_case,outputs)

    # Each control uses only single-step traces. Mutated links are never fed
    # to a subsequent operation that requires a valid chain.
    singles = [(a,b) for (_,ops),a,b in zip(inputs_by_case,payload.splitlines(True),outputs,
                                             strict=True) if len(ops)==1]
    data = b"".join(a for a,_ in singles)
    controls = {}
    for name,old,new in [
        ("capacity","indexes.size() < kDirNodeMaxEntries","indexes.size() <= kDirNodeMaxEntries"),
        ("legacy","page >= kDirNodeMaxPages","page > kDirNodeMaxPages"),
        ("word","if (page == 0)","if (page == 0 || page == std::numeric_limits<U64>::max())"),
        ("order","if (preserveOrder)","if (!preserveOrder)"),
        ("growth_link","node->setFieldU64(sfIndexPrevious, page - 1);",
         "node->setFieldU64(sfIndexPrevious, 0);"),
        ("unlink","next->setFieldU64(sfIndexPrevious, prevPage);",
         "next->setFieldU64(sfIndexPrevious, page);"),
        ("retention","if (keepRoot)","if (!keepRoot)"),
        ("empty_return","erase(node);\n\n    return true;","erase(node);\n\n    return false;")]:
        if source.count(old) != 1:
            raise SystemExit(f"Ambiguous control site {name}")
        changed = native(name,source.replace(old,new),data=data,count=len(singles))
        controls[name] = sum(x != y for x,(_,y) in zip(changed.decode("ascii").splitlines(),
                                                        singles,strict=True))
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
    with tempfile.TemporaryDirectory(prefix="xrpl-directory-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()
