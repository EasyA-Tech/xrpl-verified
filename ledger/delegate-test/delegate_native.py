"""Verify DelegateSet and permission projections against Lean 4.19.0.

Run with Python 3.10+ and a C++23 compiler with std::format and std::ranges.
Only temporary build products are written. See ../DelegateNative.md.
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
    "trust": ("src/libxrpl/tx/transactors/token/TrustSet.cpp",
        "a2cf0f295747d4954954b7455d0e2a1118f60e1a4b8522e25f94d1b1a08d1bd9"),
    "amount": ("src/libxrpl/protocol/STAmount.cpp",
        "cacae816b92a36f51c63f80a5ccded482bd2538a50c1d39f6e47b98ba3a814b6"),
    "amountHeader": ("include/xrpl/protocol/STAmount.h",
        "2547d0a51cec07ece5b3f8a43e916677b8d7f31d3a8c94c7c8d90184ea4f880f"),
    "permissionHeader": ("include/xrpl/protocol/Permissions.h",
        "e1e7e4ee02c67721e9a7e6da0b73ce3dd25713e41fe4353198d1ca2f7b043a3e"),
    "settings": ("include/xrpl/protocol/TxSettings.h",
        "a2820a43381c79a1c128db246e43d8c6106c961604a624aac3a3161876c4cc8f"),
    "set": ("src/libxrpl/tx/transactors/delegate/DelegateSet.cpp",
        "ec70ae84d278d8be29bd33c4cd31d811a7164febfee706e9bdb95d941d1b5df7"),
    "utils": ("src/libxrpl/tx/transactors/delegate/DelegateUtils.cpp",
        "99f0055034e85bdbe0a77d444801bf8b336d5562b29e1082a336b3494a6bb489"),
    "permission": ("src/libxrpl/protocol/Permissions.cpp",
        "9d31a58d21eb3e3cc6759a7d61ac21010e5846be9036d9285af4dc15e0b72221"),
    "permMacro": ("include/xrpl/protocol/detail/permissions.macro",
        "0ea270e3fbb139cb76e282534320b2fbada9635f38fe61ddf5a45c7e46658b16"),
    "txnMacro": ("include/xrpl/protocol/detail/transactions.macro",
        "e20a6706c79a7e310cc07e8ea8e17b78ed06f6ca8cb6e2f17894d36566ec557b"),
    "fields": ("include/xrpl/protocol/detail/sfields.macro",
        "c7567717e4391d7d937110f927a4444649953e9cd3bccf7f4cebd3348fe41953"),
    "sfield": ("include/xrpl/protocol/SField.h",
        "7c5847e88df4f890aed5880a4b02efdb9619f8ee55f916f765b416f253a6042f"),
    "flags": ("include/xrpl/protocol/TxFlags.h",
        "718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700"),
    "limits": ("include/xrpl/protocol/Protocol.h",
        "9753c9501720cfe45b7be5ae8aefd3cf0acc777bfc372a23cb4724858761cdcf"),
    "ter": ("include/xrpl/protocol/TER.h",
        "ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879"),
    "common": ("src/libxrpl/protocol/TxFormats.cpp",
        "fc9eff792853e07214933d6bf0ca6a9a4bf8402e22f682e2636eb78b71112afb"),
    "checker": ("src/libxrpl/tx/Transactor.cpp",
        "be4ee443d576784dc402a04a8a4b9962f3fcc807df5796e3615eb47200b69396"),
    "invoke": ("include/xrpl/tx/Transactor.h",
        "ccbde4e03ace2c156cae508d9b3fb86960b30d954552c5f3253d8caeceb6990e"),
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
    # Inline the two data files wherever the release expands the macros.
    def inline(text):
        return text.replace("#include <xrpl/protocol/detail/transactions.macro>",
                            src("txnMacro")).replace(
            "#include <xrpl/protocol/detail/permissions.macro>",src("permMacro"))

    names = sorted(set(re.findall(r"\.amendment\s*=\s*((?:feature|fix)\w+)",
                                  src("txnMacro").split("/** This transaction",1)[1])))
    features = "\n".join(f"constexpr UInt256 {n} = {i+1};" for i,n in enumerate(names))
    flags = cut("flags",40,46)
    for name in ["tfSetfAuth","tfSetFreeze","tfClearFreeze","tfMPTLock","tfMPTUnlock"]:
        value, = re.findall(r"TF_FLAG\("+name+r",\s*(0x[0-9a-fA-F]+)\)",src("flags"))
        flags += f"constexpr FlagValue {name} = {value};\n"

    # Serialize only present SField identifiers into the fixture. Preserve
    # the release packing of serialized type in the high sixteen bits.
    ids = {k:int(v) for k,v in re.findall(r"STYPE\(STI_(\w+),\s*(\d+)\)",src("sfield"))}
    fields = {name:(ids[typ]<<16)|int(n) for name,typ,n in re.findall(
        r"^(?:UN)?TYPED_SFIELD\((sf\w+),\s*(\w+),\s*(\d+)",src("fields"),re.M)}
    fields.update({name:(ids["ARRAY"]<<16)|int(n) for name,n in re.findall(
        r"^ARRAY_SFIELD\((sf\w+),\s*(\d+)",src("fields"),re.M)})
    defs = "\n".join(f"constexpr Field {k}{{{v}}};" for k,v in sorted(fields.items()))

    defs = defs.replace("constexpr Field sfSendMax{", "constexpr AmountField sfSendMax{")
    parts = {
        "payment":cut("payment",297,382), "trust":cut("trust",125,153),
        "amount":cut("amount",90,110)+cut("amount",1055,1108)+cut("amountHeader",645,655),
        "set":cut("set",24,182), "utils":cut("utils",13,50),
        "permissionHeader":inline(cut("permissionHeader",19,129)),
        # Skip the startup TxFormats cross-check and non-exercised accessors.
        "permissionMethods":inline(cut("permission",30,116)+cut("permission",147,154)+
            cut("permission",196,210)+cut("permission",226,311)),
        "checker":cut("checker",441,469), "invoke":cut("invoke",357,385),
        "common":cut("common",12,38), "settings":cut("settings",11,94),
        "txKinds":src("txnMacro"), "fields":defs, "features":features,
        "flags":flags, "limit":cut("limits",480,480),
        "ter":cut("ter",22,383), "success":cut("ter",685,690)
    }
    adapter = (HERE / "delegate.cpp.in").read_text(encoding="utf-8")
    for key, text in parts.items():
        marker = "@@" + key + "@@"
        if adapter.count(marker) != 1:
            raise SystemExit("Missing or duplicated adapter marker")
        adapter = adapter.replace(marker, text)
    return adapter

def cases():
    samples = set()
    bits = [0,1]
    high = 2**32-1
    def add(mode="S",rules=1,to=20,state=0,prior=0,owner=1,target=1,pseudo=0,
            reserve=0,page=11,dest=12,sponsor=0,rm=1,rd=1,perms=(1,)):
        enc = lambda p: p+1 if p is not None else 0
        samples.add((mode,rules,to,state,prior,owner,target,pseudo,reserve,
                     enc(page),enc(dest),sponsor,rm,rd,len(perms),*perms))

    # Compare individual permission identifiers under four independent rule sets.
    values = [*range(105),*range(65534,65551),high]
    for value,rules in itertools.product(values,range(4)):
        samples.add(("R",rules,value))
        add(rules=rules,perms=(value,))
    granular = list(range(65537,65549))
    collections = [[],[1],[1,1],[1,65538,1],[65537,65537],[1,2,3,4],
                   [1,65537,57,65548],[65548,57,65537,1]]
    collections.extend(granular[:n] for n in [9,10,11,12])
    for perms,rules,to,state in itertools.product(collections,range(4),[10,20],[0,1,2]):
        add(perms=perms,rules=rules,to=to,state=state)
    for perms,owner,target,pseudo,state in itertools.product(
            [[],[1,65537],[65545,65546,1]],bits,bits,bits,[0,1,2]):
        add(perms=perms,owner=owner,target=target,pseudo=pseudo,state=state)

    # Failures in creation, preserved metadata on replacement and two directory forms.
    for reserve,page,dest,sponsor in itertools.product(
            [0,141,139],[None,0,37],[None,0,48],[0,30]):
        add(reserve=reserve,page=page,dest=dest,sponsor=sponsor,perms=[65548,65545,1])
    for state,prior,sponsor,perms in itertools.product(
            [1,2],[0,30],[0,40],itertools.permutations([2,1,65540,65545])):
        add(state=state,prior=prior,sponsor=sponsor,perms=perms)
    for mode,state,owner,prior,rm,rd in itertools.product(
            ["S","A","D"],[0,1,2],bits,[0,30],bits,bits):
        if prior and not state:
            continue
        add(mode=mode,state=state,owner=owner,prior=prior,rm=rm,rd=rd,perms=[])
    for owner,state in itertools.product(bits,[0,1,2]):
        add(mode="A",owner=owner,state=state,perms=[1,65545])

    def query(kind,held,flags=0,fields=(),d=20,present=1,semantic=0):
        samples.add(("Q",d,present,kind,flags,semantic,len(held),*held,len(fields),*fields))

    common = [65538,131074,131075,524289,131076,327685,131099,327689,393224,
              131101,983049,458755,131113,458756,983043,131073,524300,524315,131146,917542]
    groups = {
        20:([65537,65538,65539],[393219],0x310000),
        3:([65540,65541,65542,65543,65544],[458759,262145,458754,131083,1048592],0),
        0:([65545,65546],[524291,393217,393225,327697,131086,1245189],0),
        56:([65547,65548],[1376257,524299],3)
    }
    individual = common + [f for _,fields,_ in groups.values() for f in fields]
    for kind,(perms,fields,mask) in groups.items():
        # Each subset for a single type. Include every singleton field and flag.
        for n in range(len(perms)+1):
            for held in itertools.combinations(perms,n):
                for flag in [0,high,mask,0xc0000000|mask]+[1<<i for i in range(32)]:
                    query(kind,held,flags=flag)
                for code in individual:
                    query(kind,held,fields=[code])
                for d,semantic,present in itertools.product([0,20],bits,bits):
                    query(kind,held,mask,common+fields,d,present,semantic)
                    query(kind,held,0,common,d,present,semantic)
                    query(kind,[kind+1,*held],0,common+fields,d,present,semantic)
                    query(kind,[*reversed(held),1,65539],0,fields,d,present,semantic)
        for ordered in itertools.permutations(perms):
            query(kind,ordered,mask,fields)
    for kind in [*range(104),65535]:
        for d,present in itertools.product([0,20],bits):
            query(kind,[kind+1],d=d,present=present)
            query(kind,[65537,65540,65545,65547],d=d,present=present)
    def specific(mode,rights,dst=15,fix=1,asset=2,issuer=10,cap=0,n=1,found=1,raw=1,
                 low=1,high=1,variant=0,flags=0,shape=0):
        samples.add((mode,fix,dst,asset,issuer,cap,n,found,raw,low,high,variant,
                     flags,shape,len(rights),*rights))

    pay = [[],[1],[65545],[65546],[65545,65546],[1,65546]]
    for held,dst,asset,cap,who in itertools.product(pay,[5,15],[0,1,2],[0,1,2],[0,1,2]):
        specific("P",held,dst,asset=asset,issuer=[10,dst,30][who] if asset else 0,cap=cap)
    for held,fix,dst,raw,low,high,n in itertools.product(
            pay,bits,[5,15],[0,1,2],bits,bits,[1,3,4,5,6,7]):
        specific("P",held,dst,fix=fix,raw=raw,low=low,high=high,n=n)
    for held,found,flags,shape in itertools.product(
            pay,bits,[0,0xc0000000,0x20000],[0,1,2,4,7,8,16,32]):
        specific("P",held,found=found,flags=flags,shape=shape)

    trust = [[],[21],[65537],[65538],[65539],[65537,65538,65539]]
    for held,dst,found,n,variant in itertools.product(trust,[5,15],bits,range(8),bits):
        specific("T",held,dst,issuer=dst,found=found,low=1,high=3,n=n,variant=variant)
    for held,flags,shape in itertools.product(
            trust,[0,0x10000,0x100000,0x200000,0xc0310000,0x20000],range(4)):
        specific("T",held,issuer=15,flags=flags,shape=shape)
    return sorted(samples)

def build_model(lean, proofs, tmp):
    """Compile exactly the package imports reachable from the delegate fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in ["DelegatePayment","DelegateTrust"]:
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
    names={"S":"set","A":"apply_direct","D":"delete_direct","Q":"query","R":"registry",
           "P":"payment","T":"trust_set"}
    counts=Counter()
    reg={str(i):0 for i in range(4)}
    set_phases={k:Counter() for k in ["preflight","preclaim","apply"]}
    mutations=Counter()
    direct={"A":Counter(),"D":Counter()}
    queries=Counter()
    special={"P":Counter(),"T":Counter()}
    for row,line in zip(rows,outputs):
        mode=row[0]
        counts[names[mode]]+=1
        parsed=list(map(int,line.split()))
        if mode=="R":
            good,whole,granular=parsed
            if whole and granular:
                raise SystemExit("Overlapping permission ranges")
            reg[str(row[1])]+=good
        elif mode in special:
            semantic,final=parsed
            special[mode][f"{semantic}/{final}"]+=1
        elif mode=="Q":
            whole,has,sandbox,raw,used,final,calls,n,*held=parsed
            if len(held)!=n or sorted(set(held))!=held or (n and not has):
                raise SystemExit("Bad held permissions")
            if calls!=int(bool(used and raw==0)) or calls and (not sandbox or not held):
                raise SystemExit("Bad granular dispatch")
            if row[1]==0:
                if raw or final or calls:
                    raise SystemExit("Unexpected ordinary transaction result")
                queries["ordinary"]+=1
            elif not whole:
                if raw or final or calls:
                    raise SystemExit("Unexpected whole permission result")
                queries["whole"]+=1
            elif calls:
                queries["semantic_reject" if final else "semantic_accept"]+=1
            elif used:
                queries["sandbox_reject"]+=1
            else:
                queries["no_matching_grant"]+=1
        else:
            f,c,a,delta,present,*data=parsed
            if mode=="S":
                for key,code in zip(["preflight","preclaim","apply"],[f,c,a]):
                    if code!=999:
                        set_phases[key][str(code)]+=1
            else:
                direct[mode][str(a)]+=1
            state=row[3]
            if delta!=present-int(bool(state)) or (a and delta):
                raise SystemExit("Incorrect retained owner delta")
            if not a and mode=="S":
                mutations[{1:"created",0:"updated",-1:"deleted"}[delta]]+=1
            if present:
                owner,to,p,q,sponsor,n,*perms=data
                valid_fields=[10,row[2],7,10 if state==2 else 0,row[4]] if state else [
                    10,row[2],row[9]-1,row[10],row[11]]
                expected=[1,65537] if a else list(row[15:])
                if [owner,to,p,q,sponsor]!=valid_fields or n!=len(perms) or perms!=expected:
                    raise SystemExit("Incorrect retained delegate row")
            elif data:
                raise SystemExit("Unexpected payload suffix")
    return {"cases":len(rows),"by_kind":dict(counts),"set_phases":set_phases,
            "successful_set":dict(mutations),"direct":direct,"query":dict(queries),
            "delegable_per_rules":reg,"semantic_and_dispatch":special}


EXPECTED = {
  "by_kind": {
    "apply_direct": 46,
    "delete_direct": 40,
    "payment": 2250,
    "query": 5830,
    "registry": 492,
    "set": 1125,
    "trust_set": 528
  },
  "cases": 10311,
  "cases_sha256": "491102bd3950ce54369cfb934f26a61d943883b17b95b88b79b0b824c096dbac",
  "control_disagreements": {
    "amount_equality": 72,
    "count": 24,
    "fields": 1115,
    "flags": 175,
    "limit": 156,
    "page": 190,
    "semantic": 1848,
    "size": 24,
    "sponsor": 4
  },
  "delegable_per_rules": {
    "0": 31,
    "1": 69,
    "2": 37,
    "3": 32
  },
  "direct": {
    "A": {
      "-192": 23,
      "-195": 10,
      "0": 9,
      "144": 4
    },
    "D": {
      "-195": 20,
      "0": 6,
      "144": 14
    }
  },
  "query": {
    "no_matching_grant": 993,
    "ordinary": 1188,
    "sandbox_reject": 2005,
    "semantic_accept": 1373,
    "semantic_reject": 62,
    "whole": 209
  },
  "results_sha256": "d0778c4a5ceaf7c3f4a61f26102dc61ce2705ab4036270d6a1d18beae1553268",
  "semantic_and_dispatch": {
    "P": {
      "-85/-85": 1078,
      "-85/0": 648,
      "0/-85": 28,
      "0/0": 496
    },
    "T": {
      "-85/-85": 310,
      "-85/0": 62,
      "0/-85": 111,
      "0/0": 45
    }
  },
  "set_phases": {
    "apply": {
      "-195": 10,
      "0": 431,
      "121": 10,
      "139": 18,
      "141": 18
    },
    "preclaim": {
      "-96": 53,
      "0": 487,
      "138": 18,
      "140": 7,
      "196": 9
    },
    "preflight": {
      "-252": 48,
      "-299": 503,
      "0": 574
    }
  },
  "successful_set": {
    "created": 191,
    "deleted": 12,
    "updated": 228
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
         str(HERE / "DelegateFixture.lean"),str(inputs)],env=env)
    outputs = formal.decode("ascii").splitlines()
    if len(outputs) != len(rows):
        raise SystemExit("Wrong Lean output count")
    for level in ["-O0","-O2"]:
        actual = native("delegate"+level,source,level)
        if actual != formal:
            for row,left,right in zip(rows,actual.decode("ascii").splitlines(),outputs):
                if left != right:
                    raise SystemExit(f"Disagreement at {row}, C++ {left!r}, Lean {right!r}")
            raise SystemExit("Different output framing")

    summary = observations(rows,outputs)
    controls = {}
    for name,old,new in [
        ("size","permissions.size() > kPermissionMaxSize","permissions.size() >= kPermissionMaxSize"),
        ("page","(*sle)[sfDestinationNode] = *destPage;","(*sle)[sfDestinationNode] = *page;"),
        ("sponsor","addSponsorToLedgerEntry(ctx_.getApplyViewContext(), sle);","(void)sle;"),
        ("limit","if (curLimit != saLimitAllow)","if (true || curLimit != saLimitAllow)"),
        ("amount_equality","dstAmount <= held || mayIssue","dstAmount < held || mayIssue"),
        ("count","sleOwner, sle, 1, j);","sleOwner, sle, 0, j);"),
        ("flags","unionFlags |= it->second.permittedFlags;","unionFlags &= it->second.permittedFlags;"),
        ("fields","std::ranges::any_of(heldPermissions","std::ranges::all_of(heldPermissions"),
        ("semantic","return T::checkGranularSemantics(view, tx, heldGranularPermissions);",
         "return terNO_DELEGATE_PERMISSION;")]:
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
    with tempfile.TemporaryDirectory(prefix="xrpl-delegate-") as folder:
        run(args, Path(folder).resolve())


if __name__ == "__main__":
    main()


