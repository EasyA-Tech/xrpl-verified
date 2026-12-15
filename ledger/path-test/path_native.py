"""Offline payment path construction comparison with Lean 4.19.0.

Requires Python 3.10+, C++23, and the pinned sources.
Only temporary build products are written. See ../PathNative.md.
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
    "pay": ("src/libxrpl/tx/paths/PaySteps.cpp",
        "36e31f5020cd437178d95bfb5493184cc13012043e2572e4ffa9b6d66b49e07a"),
    "path": ("include/xrpl/protocol/PathAsset.h",
        "80069907aff8480a912ee9771bdb6aeabc80cd500c5016f984d3fbefc4a8fb85"),
    "set": ("include/xrpl/protocol/STPathSet.h",
        "8c130f138ef88d3f3c65fe4d34513138bb02350c2c922ed6a06beeab6edc56c5"),
    "visitor": ("include/xrpl/protocol/Concepts.h",
        "0336b5ab6f2bebe644b88d1af0ed3c2d6d1b7010790b83ea075fe356dab42051"),
    "steps": ("include/xrpl/tx/paths/detail/Steps.h",
        "517a2b9b68781d796b77d891a26ad75266d95e1a66c8bd91edb9ca784e9b16be"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "asset": ("include/xrpl/protocol/Asset.h",
        "01d9586da2e977e63127b1f69087934479dc276d232dfac8f88cc2f188a66638"),
    "issue": ("include/xrpl/protocol/Issue.h",
        "2f9ca987af52f6cabd23de114ccb37bfd469bce471c9549a1789cffb76f4b040"),
    "issueCpp": ("src/libxrpl/protocol/Issue.cpp",
        "78f4b4eab9ec377fe25f48ed4b931cf4ad559cf2f4faccea59ccaee842658b59"),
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
        "pay":cut("pay",57,722),"visitor":cut("visitor",39,84),
        "context":cut("steps",576,632),"strand":cut("steps",308,308)+cut("steps",324,335),
        "path":cut("path",19,122)+cut("path",154,158),
        "elements":cut("set",24,121)+cut("set",341,511),
        "mode":cut("steps",41,41),
        "ter":cut("ter",22,383)+cut("ter",667,671)+cut("ter",685,690),
        "issue":cut("issue",17,33)+cut("issue",41,42)+"};\n"+cut("issue",78,82)+
                cut("issue",107,112)+cut("issue",124,128)+cut("issueCpp",53,57)+cut("issueCpp",65,69),
        "asset":cut("asset",51,80)+cut("asset",114,130)+cut("asset",140,141)+"""
    template<class T>bool holds()const{return std::holds_alternative<T>(issue_);}
    template<class T>T const& get()const{return std::get<T>(issue_);}
    template<class T>T& get(){return std::get<T>(issue_);}
    AccountID getIssuer()const{return visit([](auto const& a){return a.getIssuer();});}
};
"""+cut("asset",229,245)+cut("asset",307,311)+cut("asset",322,328),
    }
    adapter = (HERE / "path.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

GROUPS=["steps","endpoints","elements","neighbors","offers","factories","collection"]
def cases():
    rows=set()
    X=(0,0,0)
    I=(0,2,30)
    J=(0,2,31)
    K=(0,3,32)
    M=(1,4,33)
    P=(1,5,34)
    assets=[X,I,J,K,M,P]
    def account(a): return (a+1,0,0,0,0)
    def issue(i): return (0,0,0,0,i+1)
    def price(token,with_issuer=True):
        t,k,i=token
        return (0,t+1,k,i if t else 0,i+1 if with_issuer else 0)
    def offer(token): return price(token,token!=X)
    def add(group,dst,cap,paths,mode=0,policy=0,defaults=0,src=10,dest=20,all_paths=False):
        row=(group,2 if all_paths else 1,src,dest,mode,defaults,policy,
             *dst,*(cap or (2,0,0)),len(paths))
        for path in paths:
            row+=(len(path),)
            for elem in path: row+=elem
        rows.add(row)
    ac=[account(x) for x in [10,20,30,31,33]]
    books=list(map(offer,assets))
    swap=books+[price(I,False),price(M,False),issue(31)]
    left=[account(0),ac[0],ac[2],(11,1,0,0,1),(11,1,2,0,11),offer(I),offer(X),offer(M)]
    for first,last,current,a,b in itertools.product([0,1],[0,1],assets,left,ac+swap):
        rows.add((0,0,first,last,*current,*a,*b))
    bad_assets=[(0,2,0),(0,0,30),(1,4,0),(0,2,1),(1,4,1)]
    for src,dest,dst,cap in itertools.product([0,1,10,30,33],[0,1,10,20,30,34],
            assets+bad_assets,[None]+assets+bad_assets):
        add(1,dst,cap,[[]],src=src,dest=dest)
    illegal=[(0,0,0,0,0),account(0),account(1),issue(0),issue(1),price(X),
             (31,1,2,0,0),(31,0,0,0,31),(31,2,4,33,0),
             (0,1,0,0,31),(0,2,4,33,32),(0,1,2,0,2),(0,2,4,1,2)]
    for dst,cap,e,mode in itertools.product(assets,[None,X,I,M],illegal+ac+swap,range(3)):
        add(2,dst,cap,[[e]],mode)
    for a,b,dst,cap in itertools.product(ac+swap,ac+swap,[X,I,M],[None,X,I,M]):
        add(3,dst,cap,[[a,b]])
    for dst,cap,mid,mode in itertools.product(assets,[None]+assets,assets,range(3)):
        add(4,dst,cap,[[offer(mid),offer(dst)]],mode)
        add(4,dst,cap,[[account(31),offer(mid),account(30)]],mode)
    options=[[],[account(30)],[offer(M)],[offer(I),offer(X)],[issue(30)]]
    for dst,cap,p,policy in itertools.product([X,I,M],[None,X,I,M],options,range(8)):
        add(5,dst,cap,[p],policy=policy)
    sets=[[],[[]],[[account(30)],[account(31)]],[[],[],[account(30)]],
          [[account(30)],[account(30)],[offer(K)]],[[account(30)],[account(0)]],
          [[offer(X)],[offer(M)]],[[offer(K)],[account(30)]],[[],[offer(K)],[]]]
    for dst,cap,defaults,policy,paths in itertools.product(
            [X,I,M],[None,X,I,M],[0,1],range(8),sets):
        add(6,dst,cap,paths,policy=policy,defaults=defaults,all_paths=True)
    return sorted(rows)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the path fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["RouteBuild"]:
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
    status=[Counter(),Counter(),Counter()]
    events=Counter()
    for row,line in zip(rows,outputs):
        mode=row[1]
        groups[GROUPS[row[0]]]+=1
        out=list(map(int,line.split()))
        if out[0]!=mode: raise SystemExit("Incorrect mode")
        status[mode][str(out[1])]+=1
        pos=2
        if mode==2:
            events["exceptions"]+=out[2]
            count=out[3]
            pos=4
        else:
            count=1
        for _ in range(count):
            if not mode:
                n=int(out[1]==0)
            else:
                n=out[pos]
                pos+=1
                events["strands"]+=n>0
                events["multi_step"]+=n>1
            for _ in range(n):
                events[["xrp","mpt","direct","book"][out[pos]]]+=1
                pos+=7
        if pos!=len(out): raise SystemExit("Unexpected step encoding")
    return {"cases":len(rows),"groups":dict(groups),"steps":dict(status[0]),
            "one":dict(status[1]),"all":dict(status[2]),"events":dict(events)}

EXPECTED = {
  "all": {
    "-274": 96,
    "-290": 189,
    "-291": 435,
    "-94": 190,
    "-96": 218,
    "0": 479,
    "133": 121
  },
  "cases": 14664,
  "cases_sha256": "518af1d80ef443c3c7b0898cbd4a95787f0fb5d1e55f4e8ed0f8dbdc37e1153b",
  "control_disagreements": {
    "adjacent": 515,
    "consistency": 514,
    "conversion": 110,
    "default_error": 205,
    "destination": 4230,
    "duplicate": 227,
    "final_xrp": 1095,
    "hard_failure": 243,
    "initial_xrp": 1027,
    "issuer": 3134,
    "last_failure": 309,
    "leading": 3512,
    "mpt_before": 55,
    "mpt_match": 66,
    "native_pair": 316,
    "reserved": 168,
    "reversed": 3117
  },
  "events": {
    "book": 8292,
    "direct": 5618,
    "exceptions": 0,
    "mpt": 2493,
    "multi_step": 4238,
    "strands": 4265,
    "xrp": 2170
  },
  "groups": {
    "collection": 1728,
    "elements": 1944,
    "endpoints": 3960,
    "factories": 480,
    "neighbors": 2352,
    "offers": 1512,
    "steps": 2688
  },
  "one": {
    "-290": 50,
    "-291": 6408,
    "-94": 69,
    "-96": 64,
    "0": 3571,
    "133": 86
  },
  "results_sha256": "c6bd2e3e85f330c1b9a5eea466fc167239221d7c6f09720f6954801bd540a2e6",
  "steps": {
    "-291": 420,
    "0": 2268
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
        return result

    formal = subprocess.check_output(
        [args.lean,"--trust=0","-DwarningAsError=true","--run",
         str(HERE / "PathFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("path"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("initial_xrp","ctx.isFirst && e1->isAccount()","false && e1->isAccount()"),
        ("final_xrp","ctx.isLast && isXRPAccount(*e1)","false && isXRPAccount(*e1)"),
        ("native_pair","if (isXRP(curAsset) && outAsset.isXRP())","if (false)"),
        ("issuer","? e2->getIssuerID()", "? noAccount()"),
        ("reversed","ctx, e1->getAccountID(), e2->getAccountID(), issue.currency",
         "ctx, e2->getAccountID(), e1->getAccountID(), issue.currency"),
        ("reserved","(src == noAccount())","false"),
        ("mpt_before","if (i > 0 && path[i - 1].hasMPT()","if (false && path[i - 1].hasMPT()"),
        ("mpt_match","if (hasMPT && hasIssuer && (pe.getIssuerID() != getMPTIssuer(pe.getMPTID())))","if (false)"),
        ("leading","if (sendMaxAsset && sendMaxAsset->getIssuer() != src","if (false && sendMaxAsset->getIssuer() != src"),
        ("conversion","offerCrossing != OfferCrossing::No &&","false &&"),
        ("destination","normPath.emplace_back(dst, std::nullopt, std::nullopt);","(void)dst;"),
        ("adjacent","if (curAsset.getIssuer() != next->getAccountID() && !isXRP(next->getAccountID()))",
         "if (false)"),
        ("consistency","if (!checkStrand())","if (false)"),
        ("duplicate","if (!hasStrand)","if (true)"),
        ("hard_failure","if (isTemMalformed(ter))","if (false)"),
        ("default_error","isTemMalformed(ter) || paths.empty()","true"),
        ("last_failure","return {lastFailTer, std::move(result)};","return {terNO_LINE, std::move(result)};")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-path-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()



