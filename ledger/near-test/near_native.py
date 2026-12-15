"""Compare a pinned IOU checkNear body with StepNear and independent binary64 probes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "src/libxrpl/tx/paths/PaySteps.cpp":
        "36e31f5020cd437178d95bfb5493184cc13012043e2572e4ffa9b6d66b49e07a",
    "include/xrpl/protocol/IOUAmount.h":
        "741de0f39b3068ba6d132619723522c09701b044e5b21d933283769ab168866b",
}

CONTROLS = {
    "gap": ("> 1)", ">= 1)"),
    "early_tiny": ("if (abs(expected", "if (actual.exponent() < -20) return true;\n    if (abs(expected"),
    "tiny_strictness": ("< -20", "<= -20"),
    "tiny_direction": ("actual.exponent() < -20", "expected.exponent() < -20"),
    "alignment": ("expected.mantissa() / 10", "expected.mantissa() / 11"),
    "strict_ratio": ("r <= ratTol", "r < ratTol"),
    "exact_decimal": ("return r <= ratTol;",
        "(void)r; (void)ratTol; return static_cast<__int128>(std::abs(a-b))*1000 <= std::max(std::abs(a),std::abs(b));"),
    "tolerance": ("0.001;", "0.001001;"),
}
EXPECTED = {
    "accepted": 5524,
    "binary64_triples": 10859,
    "cases": 11313,
    "cases_sha256": "8c0be2e586195a61974576dfff56e11d90790361ec1d8d6c158a4c4a9b8ba7ff",
    "control_disagreements": {
        "alignment": 35,
        "early_tiny": 106,
        "exact_decimal": 11,
        "gap": 162,
        "strict_ratio": 29,
        "tiny_direction": 35,
        "tiny_strictness": 50,
        "tolerance": 5244,
    },
    "results_sha256": "f34b1065822027b0c8d18aad1bfeada1e7fa643b706a8d529a5aa1e8d497dc74",
}


def sources(args):
    if args.release:
        files = [(args.release / name).read_bytes() for name in PINS]
    else:
        with tarfile.open(args.archive, mode="r:gz") as archive:
            files = []
            for path in PINS:
                info = archive.getmember(path)
                if not info.isfile():
                    raise SystemExit(f"Unexpected source type for {path}")
                files.append(archive.extractfile(info).read())
    for (path, digest), data in zip(PINS.items(), files):
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Unexpected pinned source {path}")
    cpp, hdr = [data.decode("utf-8").splitlines(keepends=True) for data in files]
    function = "".join(cpp[34:55])
    variants = []
    for name, (old, new) in CONTROLS.items():
        if function.count(old) != 1:
            raise SystemExit(f"Expected one control site for {name}")
        variants.append(function.replace(old, new).replace("checkNear(", f"c_{name}("))
    return ((HERE / "near.cpp.in").read_text(encoding="utf-8")
        .replace("@fields@", "".join(hdr[27:31]))
        .replace("@accessors@", "".join(hdr[164:175]))
        .replace("@function@", function)
        .replace("@controls@", "\n".join(variants))
        .replace("@calls@", "".join(f" << ' ' << c_{name}(x,y)" for name in CONTROLS)))


def samples():
    lo, hi = 10**15, 10**16 - 1
    for a in (lo, hi, -lo, -hi):
        for b in (lo, -lo, lo+1, hi, -hi):
            for e in (-96, -22, -21, -20, -19, 0, 79, 80):
                for f in range(max(-96,e-2), min(80,e+2)+1):
                    yield a,e,b,f
    for pair in ((0,-100), (0,0), (lo,-96), (lo,0), (hi,80)):
        for other in ((0,-100), (0,0)):
            yield (*pair,*other)
            yield (*other,*pair)
    # Exact decimal boundary, first possible one-extra acceptance,
    # integer conversion ties and both sides of powers of two.
    for center in (lo*2, 2**62//596, 2**53, hi, 4*lo):
        for d in range(center-1010, center+1011, 7):
            if not lo <= d <= hi:
                continue
            for n in range(d//1000-1, d//1000+3):
                yield d,0,d-n,0
                yield -(d-n),5,-d,5
    for center in (2**62//596,2**53,hi):
        for step in range(-2,3):
            n = center//1000 + step
            for delta in range(-4,5):
                d = 1000*n + delta
                if d <= hi:
                    yield d,0,d-n,0
    for i in range(20):
        # Include numerator rounding at spacing 4 with opposite signs.
        yield hi-i,0,-hi,0
        yield 2**53+i,0, -(2**53-i//2),0
        yield hi-i,-1,lo,0
        yield lo,0,hi-i,-1


def run(args, work):
    env = os.environ.copy()
    source = work / "near.cpp"
    source.write_text(sources(args),encoding="utf-8")
    exe = work / "near"
    subprocess.run([args.cxx, "-std=c++20", "-O2", "-fno-fast-math", "-Wall", "-Werror",
                    str(source), "-o", str(exe)],check=True)
    rows = sorted(set(samples()))
    payload = "".join(" ".join(map(str,row))+"\n" for row in rows).encode("ascii")
    test = work / "cases"
    test.write_bytes(payload)
    native = subprocess.check_output([str(exe)],input=payload).splitlines()
    if not args.lean_path:
        env["LEAN_PATH"] = str(work)
        for stem in ["StepNearGrid","StepNearBinary","StepNear"]:
            subprocess.run([args.lean, "--trust=0", "-DwarningAsError=true",
                            "-o", str(work / (stem+".olean")), stem+".lean"],
                           cwd=args.proof_dir, env=env, check=True)
    else:
        env["LEAN_PATH"] = args.lean_path
    lean = subprocess.check_output([args.lean, "--trust=0", "-DwarningAsError=true",
        "--run", str(HERE / "NearFixture.lean"), str(test)], env=env)
    formal = lean.splitlines()
    if len(native) != len(rows) or len(formal) != len(rows):
        raise SystemExit("Incomplete comparison")
    differences = dict.fromkeys(CONTROLS, 0)
    hits = probes = 0
    for i,(row,ref,got) in enumerate(zip(rows,formal,native)):
        expected = ref.split()
        actual = got.split()
        if len(expected) != 4 or len(actual) != 4 + len(CONTROLS) or expected != actual[:4]:
            raise SystemExit(f"Mismatch at {i} {row}: {ref!r} vs {got!r}")
        hits += int(expected[0])
        probes += int(expected[2] != b"0")
        for key, changed in zip(CONTROLS,actual[4:]):
            differences[key] += int(changed != expected[0])
    if not all(differences.values()):
        raise SystemExit(f"Undetected control: {differences}")
    out = {"cases":len(rows),"accepted":hits,"binary64_triples":probes,
        "control_disagreements":differences,
        "cases_sha256":hashlib.sha256(payload).hexdigest(),
        "results_sha256":hashlib.sha256(lean).hexdigest()}
    if EXPECTED != out:
        raise SystemExit(f"Unexpected result: {out}")
    print(json.dumps(out,indent=2,sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--cxx", default="clang++")
    model = parser.add_mutually_exclusive_group()
    model.add_argument("--lean-path")
    model.add_argument("--proof-dir",type=Path,default=HERE.parent/"proofs")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--release",type=Path)
    source.add_argument("--archive",type=Path,default=HERE.parent/"sources"/"xrpl-3.5.0.tar.gz")
    args = parser.parse_args()
    if not shutil.which(args.lean):
        raise SystemExit("Cannot find Lean")
    args.lean = str(Path(shutil.which(args.lean)).absolute())
    with tempfile.TemporaryDirectory(prefix="xrpl-near-") as folder:
        run(args,Path(folder).resolve())


if __name__ == "__main__":
    main()
