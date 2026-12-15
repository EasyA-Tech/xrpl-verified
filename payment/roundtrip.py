"""Replay the two Lean round trip witnesses against pinned C++ excerpts."""
import argparse
import itertools
from pathlib import Path
import runpy
import subprocess
import tempfile

root = Path(__file__).resolve().parent
swap = runpy.run_path(str(root/'poolswap-test'/'poolswap_native.py'))
program = swap['pinned_code'](argparse.Namespace(release=None,archive=root.parent/'ledger'/'sources'/'xrpl-3.5.0.tar.gz'))
profiles = list(itertools.product(range(4),range(4),[(100,1000,90,98),(250,0,200,250)]))

def quote(exe, inputs, expected):
    result = subprocess.check_output([str(exe)], input=''.join(inputs), text=True).splitlines()
    wanted = [f'{i} {ans} 0' for i,ans in enumerate(expected)]
    if result != wanted:
        raise SystemExit(f'Quote mismatch: {result[:3]} versus {wanted[:3]}')
    return [int(line.split()[1]) for line in result]

def row(i,op,s,r,ki,ko,a,b,v,t):
    return f'{i} {op} {s} {r} {ki} {ko} {a} 0 {b} 0 {v} 0 {t}\n'

def run(exe):
    left = quote(exe,[row(i,0,s,r,0,1,1000,1000,x,t) for i,(s,r,(x,t,y,z)) in enumerate(profiles)],
                 [p[2] for s,r,p in profiles])
    right = quote(exe,[row(i,0,s,r,1,0,1000-left[i],1000+x,left[i],t)
                       for i,(s,r,(x,t,y,z)) in enumerate(profiles)],[p[3] for s,r,p in profiles])
    back = quote(exe,[row(i,1,s,r,1,0,1000-left[i],1000+x,right[i],t)
                      for i,(s,r,(x,t,y,z)) in enumerate(profiles)],left)
    if left != back or any(z>x or (t and z>=x) for (_,_,(x,t,_,_)),z in zip(profiles,right)):
        raise SystemExit('Round trip condition failed')

with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp)/'roundtrip.cpp'
    src.write_text(program)
    exe = Path(tmp)/'roundtrip'
    for level in ['-O0','-O2']:
        subprocess.run(['clang++','-std=c++23',level,str(src),'-o',str(exe)],check=True)
        run(exe)
        print(level, len(profiles), 'three-quote sequences matched')
