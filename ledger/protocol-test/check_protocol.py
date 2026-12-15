"""Standalone scenario replay for the 33-check normal-return application model."""
from concurrent.futures import ThreadPoolExecutor
import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

def build_model(lean, proofs, tmp, fixture=HERE/'ProtocolFixture.lean'):
    """Compile exactly the package imports reachable from the fixture."""
    deps = {}
    def collect(name):
        if name == "Std" or name in deps:
            return
        text = (proofs / (name + ".lean")).read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (\w+)", text, re.M))
        for sub in deps[name]:
            collect(sub)
    for name in re.findall(r"^import (\w+)", fixture.read_text(),re.M):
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
    with ThreadPoolExecutor(max_workers=4) as pool:
        while pending:
            ready = sorted(name for name in pending if not (deps[name] & pending))
            if not ready:
                raise SystemExit("Cyclic module imports")
            list(pool.map(compile_one, ready))
            pending.difference_update(ready)
    return str(output)


def run():
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',default=os.environ.get('LEAN','lean'))
    parser.add_argument('--lean-path',help='Optional precompiled package module directory')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='xrpl-dispatch-') as w:
        lean_path=args.lean_path or build_model(args.lean,HERE.parent/'proofs',Path(w))
        text=subprocess.check_output([args.lean,'--trust=0','-DwarningAsError=true','ProtocolFixture.lean'],
            cwd=HERE,env=dict(os.environ,LEAN_PATH=str(Path(lean_path).resolve())))
    rows=text.decode().splitlines()
    digest='b2a7f4d82054c6eb11adbac8a73c1b6ba1e0b5cf7506248daf29925237d23905'
    if hashlib.sha256(text).hexdigest()!=digest or text!=(HERE.parent/'evidence/protocol.log').read_bytes():
        raise ValueError('dispatch fixture transcript changed')
    unique={tuple(s.split()[:5]) for s in rows}
    counts=Counter(' '.join(s.split()[6:8]) for s in rows)
    if len(rows)!=688 or len(unique)!=688 or len({r[0] for r in unique})!=86:
        raise ValueError('scenario inventory')
    for row in rows:
        tx,n,first,second,dry,tags,mode,rc,*rest=row.split()
        expected=('exclude','-181',[]) if second=='true' else (
           ('applied','145',['burn','2','sender','98','receiver','-1']) if first=='true' else
           ('dry','147' if tags!='[]' else '0',['burn','0']) if dry=='true' else
           ('applied','147',['burn','2','sender','98','receiver','-1']) if tags!='[]' else
           ('applied','0',['burn','2','sender','78','receiver','20']))
        if (mode,rc,rest)!=expected:
            raise ValueError(row)
    print('Matched all 688 synthetic dispatches across 86 transaction codes.')
    print(dict(sorted(counts.items())))

if __name__=='__main__':
    run()
